import XProxy.K8sSpec

namespace XProxy

/-- 3-tier policy hierarchy from `kubernetes-sigs/network-policy-api` (`v1beta1.ClusterNetworkPolicy`). -/
inductive PolicyTier where
  | admin
  | networkPolicy
  | baseline
  deriving DecidableEq, Repr

inductive PolicyDirection where
  | egress
  | ingress
  deriving DecidableEq, Repr

inductive PolicyAction where
  | accept
  | deny
  | pass
  deriving DecidableEq, Repr

/-- Deterministic tie-breaking rank: `Deny < Accept < Pass` (fail-closed). -/
def actionRank : PolicyAction → Nat
  | .deny => 0
  | .accept => 1
  | .pass => 2

def ruleBetter (p1 : Nat) (a1 : PolicyAction) (p2 : Nat) (a2 : PolicyAction) : Bool :=
  (p1 < p2) || (p1 == p2 && actionRank a1 < actionRank a2)

structure PolicyKey where
  dstIp : IpAddr
  srcIp : IpAddr
  proto : Proto
  dstPort : Port
  deriving DecidableEq, Repr

structure PolicyRule where
  tier : PolicyTier
  direction : PolicyDirection
  priority : Nat
  key : PolicyKey
  action : PolicyAction
  deriving DecidableEq, Repr

structure PolicySnapshot where
  rules : List PolicyRule
  isolatedEgress : List IpAddr
  isolatedIngress : List IpAddr
  deriving DecidableEq, Repr

/-- Flattened O(1)-set 3-tier `nf_tables` policy table (fixed maps + 2 isolation sets). -/
structure PolicyTable where
  adminEgress : List (PolicyKey × PolicyAction)
  adminIngress : List (PolicyKey × PolicyAction)
  npEgress : List (PolicyKey × PolicyAction)
  npIngress : List (PolicyKey × PolicyAction)
  baselineEgress : List (PolicyKey × PolicyAction)
  baselineIngress : List (PolicyKey × PolicyAction)
  isolatedEgress : List IpAddr
  isolatedIngress : List IpAddr
  deriving DecidableEq, Repr

/-- Picks the winning `(priority, action)` for `(tier, dir, key)` using deterministic
    `(priority, actionRank)` ordering (`Deny < Accept < Pass`). -/
def bestRuleInTier (rules : List PolicyRule) (tier : PolicyTier) (dir : PolicyDirection)
    (key : PolicyKey) : Option (Nat × PolicyAction) :=
  rules.foldl (fun acc r =>
    if r.tier = tier ∧ r.direction = dir ∧ r.key = key then
      match acc with
      | none => some (r.priority, r.action)
      | some (bp, ba) => if ruleBetter r.priority r.action bp ba then some (r.priority, r.action) else acc
    else acc) none

def evalTierSpec (rules : List PolicyRule) (tier : PolicyTier) (dir : PolicyDirection)
    (key : PolicyKey) : Option PolicyAction :=
  match bestRuleInTier rules tier dir key with
  | some (_, .accept) => some .accept
  | some (_, .deny) => some .deny
  | some (_, .pass) => none
  | none => none

def isIsolated (iso : List IpAddr) (dir : PolicyDirection) (key : PolicyKey) : Bool :=
  match dir with
  | .egress => iso.contains key.srcIp
  | .ingress => iso.contains key.dstIp

/-- Reference single-direction 3-tier Kubernetes policy semantics:
    `Admin` -> `NetworkPolicy` (unmatched isolated pod = `Deny`) -> `Baseline` -> `Accept`. -/
def evalPolicyDirSpec (snap : PolicySnapshot) (dir : PolicyDirection) (key : PolicyKey) : PolicyAction :=
  match evalTierSpec snap.rules .admin dir key with
  | some a => a
  | none =>
    match evalTierSpec snap.rules .networkPolicy dir key with
    | some a => a
    | none =>
      let iso := match dir with | .egress => snap.isolatedEgress | .ingress => snap.isolatedIngress
      if isIsolated iso dir key then .deny
      else
        match evalTierSpec snap.rules .baseline dir key with
        | some a => a
        | none => .accept

/-- Combined Kubernetes packet decision: `Accept` iff both `Egress` and `Ingress` evaluate to `Accept`. -/
def evalPolicySpec (snap : PolicySnapshot) (key : PolicyKey) : PolicyAction :=
  if evalPolicyDirSpec snap .egress key = .accept ∧ evalPolicyDirSpec snap .ingress key = .accept
  then .accept else .deny

def lookupPolicyMap (m : List (PolicyKey × PolicyAction)) (key : PolicyKey) :
    Option PolicyAction :=
  match m with
  | [] => none
  | (k, a) :: rest => if k = key then some a else lookupPolicyMap rest key

def compileTier (rules : List PolicyRule) (tier : PolicyTier) (dir : PolicyDirection) :
    List (PolicyKey × PolicyAction) :=
  let keys := ((rules.filter (fun r => r.tier = tier ∧ r.direction = dir)).map (fun r => r.key)).eraseDups
  keys.filterMap (fun k =>
    match evalTierSpec rules tier dir k with
    | some a => some (k, a)
    | none => none)

def compilePolicy (snap : PolicySnapshot) : PolicyTable :=
  { adminEgress := compileTier snap.rules .admin .egress
    adminIngress := compileTier snap.rules .admin .ingress
    npEgress := compileTier snap.rules .networkPolicy .egress
    npIngress := compileTier snap.rules .networkPolicy .ingress
    baselineEgress := compileTier snap.rules .baseline .egress
    baselineIngress := compileTier snap.rules .baseline .ingress
    isolatedEgress := snap.isolatedEgress.eraseDups
    isolatedIngress := snap.isolatedIngress.eraseDups }

def evalPolicyDirNft (tbl : PolicyTable) (dir : PolicyDirection) (key : PolicyKey) : PolicyAction :=
  let (admin, np, base, iso) := match dir with
    | .egress => (tbl.adminEgress, tbl.npEgress, tbl.baselineEgress, tbl.isolatedEgress)
    | .ingress => (tbl.adminIngress, tbl.npIngress, tbl.baselineIngress, tbl.isolatedIngress)
  match lookupPolicyMap admin key with
  | some a => a
  | none =>
    match lookupPolicyMap np key with
    | some a => a
    | none =>
      if isIsolated iso dir key then .deny
      else
        match lookupPolicyMap base key with
        | some a => a
        | none => .accept

def evalPolicyNft (tbl : PolicyTable) (key : PolicyKey) : PolicyAction :=
  if evalPolicyDirNft tbl .egress key = .accept ∧ evalPolicyDirNft tbl .ingress key = .accept
  then .accept else .deny

private theorem foldl_bestRule_none_of_not_mem
    (rules : List PolicyRule) (tier : PolicyTier) (dir : PolicyDirection) (key : PolicyKey)
    (h : ∀ r ∈ rules, ¬ (r.tier = tier ∧ r.direction = dir ∧ r.key = key)) :
    bestRuleInTier rules tier dir key = none := by
  unfold bestRuleInTier
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    have hr : ¬ (r.tier = tier ∧ r.direction = dir ∧ r.key = key) := h r (by simp)
    simp only [hr, ↓reduceIte]
    exact ih (fun r' hr' => h r' (by simp [hr']))

private theorem lookup_filterMap_eq
    (keys : List PolicyKey) (f : PolicyKey → Option PolicyAction) (key : PolicyKey) :
    lookupPolicyMap (keys.filterMap (fun k => (f k).map (fun a => (k, a)))) key =
      if key ∈ keys then f key else none := by
  induction keys with
  | nil => simp [lookupPolicyMap]
  | cons k ks ih =>
    simp only [List.filterMap_cons, List.mem_cons]
    cases hfk : f k with
    | none =>
      simp only [Option.map_none, ih]
      by_cases hk : key = k
      · subst hk
        by_cases hmem : key ∈ ks <;> simp [hmem, hfk]
      · simp [hk]
    | some a =>
      simp only [Option.map_some, lookupPolicyMap]
      by_cases hk : k = key
      · subst hk; simp [hfk]
      · have hne : key ≠ k := Ne.symm hk
        simp [hk, hne, ih]

private theorem lookup_compileTier (rules : List PolicyRule) (tier : PolicyTier)
    (dir : PolicyDirection) (key : PolicyKey) :
    lookupPolicyMap (compileTier rules tier dir) key = evalTierSpec rules tier dir key := by
  unfold compileTier
  have hfm :
      (((rules.filter (fun r => r.tier = tier ∧ r.direction = dir)).map (fun r => r.key)).eraseDups).filterMap
        (fun k => match evalTierSpec rules tier dir k with | some a => some (k, a) | none => none)
      = (((rules.filter (fun r => r.tier = tier ∧ r.direction = dir)).map (fun r => r.key)).eraseDups).filterMap
        (fun k => (evalTierSpec rules tier dir k).map (fun a => (k, a))) := by
    congr 1; funext k; cases evalTierSpec rules tier dir k <;> rfl
  rw [hfm, lookup_filterMap_eq]
  split
  · rfl
  · rename_i hnot
    have hnone : bestRuleInTier rules tier dir key = none := by
      apply foldl_bestRule_none_of_not_mem
      intro r hr ⟨ht, hd, hk⟩
      apply hnot
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true ⟨ht, hd⟩⟩, hk⟩
    simp [evalTierSpec, hnone]

private theorem isIsolated_eraseDups (iso : List IpAddr) (dir : PolicyDirection) (key : PolicyKey) :
    isIsolated iso.eraseDups dir key = isIsolated iso dir key := by
  cases dir <;> simp [isIsolated, List.mem_eraseDups]
/-- Per-direction compiler correctness: flattened 3-tier O(1) maps + isolation set match spec. -/
theorem policy_dir_compiler_correct (snap : PolicySnapshot) (dir : PolicyDirection) (key : PolicyKey) :
    evalPolicyDirNft (compilePolicy snap) dir key = evalPolicyDirSpec snap dir key := by
  cases dir <;>
    simp only [evalPolicyDirNft, evalPolicyDirSpec, compilePolicy, lookup_compileTier, isIsolated_eraseDups]

/-- Main theorem: combined Egress && Ingress flattened 3-tier compiler matches spec for every packet. -/
theorem policy_compiler_correct (snap : PolicySnapshot) (key : PolicyKey) :
    evalPolicyNft (compilePolicy snap) key = evalPolicySpec snap key := by
  unfold evalPolicyNft evalPolicySpec
  simp only [policy_dir_compiler_correct]

/-- Security invariant 1: an `Admin` tier `Accept` or `Deny` decision cannot be overridden
    by `NetworkPolicy`, pod isolation, or `Baseline` tier rules. -/
theorem admin_tier_cannot_be_overridden
    (snap : PolicySnapshot) (dir : PolicyDirection) (key : PolicyKey) (a : PolicyAction)
    (hadmin : evalTierSpec snap.rules .admin dir key = some a) :
    evalPolicyDirNft (compilePolicy snap) dir key = a := by
  rw [policy_dir_compiler_correct]
  unfold evalPolicyDirSpec
  simp [hadmin]

/-- Security invariant 2: a pod isolated by `NetworkPolicy` with no matching `Admin` or
    `NetworkPolicy` rule is `Deny` regardless of any `Baseline` tier rules. -/
theorem isolated_pod_default_deny
    (snap : PolicySnapshot) (dir : PolicyDirection) (key : PolicyKey)
    (hadmin : evalTierSpec snap.rules .admin dir key = none)
    (hnp : evalTierSpec snap.rules .networkPolicy dir key = none)
    (hiso : isIsolated (match dir with | .egress => snap.isolatedEgress | .ingress => snap.isolatedIngress) dir key = true) :
    evalPolicyDirNft (compilePolicy snap) dir key = .deny := by
  rw [policy_dir_compiler_correct]
  unfold evalPolicyDirSpec
  cases dir <;> simp [hadmin, hnp, hiso]

/-- Incremental policy batch operations matching `proxy_core::policy::PolicyOp`. -/
inductive PolicyOp where
  | addRule (tier : PolicyTier) (dir : PolicyDirection) (key : PolicyKey) (action : PolicyAction)
  | delRule (tier : PolicyTier) (dir : PolicyDirection) (key : PolicyKey)
  | addIso (dir : PolicyDirection) (ip : IpAddr)
  | delIso (dir : PolicyDirection) (ip : IpAddr)
  deriving DecidableEq, Repr

def planMapDiff (tier : PolicyTier) (dir : PolicyDirection)
    (oldM newM : List (PolicyKey × PolicyAction)) : List PolicyOp :=
  let dels := oldM.filterMap (fun (k, a) =>
    if lookupPolicyMap newM k = some a then none else some (.delRule tier dir k))
  let adds := newM.filterMap (fun (k, a) =>
    if lookupPolicyMap oldM k = some a then none else some (.addRule tier dir k a))
  dels ++ adds
def planIsoDiff (dir : PolicyDirection) (oldI newI : List IpAddr) : List PolicyOp :=
  let adds := newI.filterMap (fun ip => if oldI.contains ip then none else some (.addIso dir ip))
  let dels := oldI.filterMap (fun ip => if newI.contains ip then none else some (.delIso dir ip))
  adds ++ dels

def planPolicyDiff (oldTbl newTbl : PolicyTable) : List PolicyOp :=
  planMapDiff .admin .egress oldTbl.adminEgress newTbl.adminEgress ++
  planMapDiff .admin .ingress oldTbl.adminIngress newTbl.adminIngress ++
  planMapDiff .networkPolicy .egress oldTbl.npEgress newTbl.npEgress ++
  planMapDiff .networkPolicy .ingress oldTbl.npIngress newTbl.npIngress ++
  planMapDiff .baseline .egress oldTbl.baselineEgress newTbl.baselineEgress ++
  planMapDiff .baseline .ingress oldTbl.baselineIngress newTbl.baselineIngress ++
  planIsoDiff .egress oldTbl.isolatedEgress newTbl.isolatedEgress ++
  planIsoDiff .ingress oldTbl.isolatedIngress newTbl.isolatedIngress

def applyMapOp (m : List (PolicyKey × PolicyAction)) (k : PolicyKey) (act : Option PolicyAction) :
    List (PolicyKey × PolicyAction) :=
  let filtered := m.filter (fun (ek, _) => ek != k)
  match act with
  | some a => (k, a) :: filtered
  | none => filtered

def applyPolicyOp (tbl : PolicyTable) (op : PolicyOp) : PolicyTable :=
  match op with
  | .addRule .admin .egress k a => { tbl with adminEgress := applyMapOp tbl.adminEgress k (some a) }
  | .addRule .admin .ingress k a => { tbl with adminIngress := applyMapOp tbl.adminIngress k (some a) }
  | .addRule .networkPolicy .egress k a => { tbl with npEgress := applyMapOp tbl.npEgress k (some a) }
  | .addRule .networkPolicy .ingress k a => { tbl with npIngress := applyMapOp tbl.npIngress k (some a) }
  | .addRule .baseline .egress k a => { tbl with baselineEgress := applyMapOp tbl.baselineEgress k (some a) }
  | .addRule .baseline .ingress k a => { tbl with baselineIngress := applyMapOp tbl.baselineIngress k (some a) }
  | .delRule .admin .egress k => { tbl with adminEgress := applyMapOp tbl.adminEgress k none }
  | .delRule .admin .ingress k => { tbl with adminIngress := applyMapOp tbl.adminIngress k none }
  | .delRule .networkPolicy .egress k => { tbl with npEgress := applyMapOp tbl.npEgress k none }
  | .delRule .networkPolicy .ingress k => { tbl with npIngress := applyMapOp tbl.npIngress k none }
  | .delRule .baseline .egress k => { tbl with baselineEgress := applyMapOp tbl.baselineEgress k none }
  | .delRule .baseline .ingress k => { tbl with baselineIngress := applyMapOp tbl.baselineIngress k none }
  | .addIso .egress ip => { tbl with isolatedEgress := ip :: tbl.isolatedEgress.filter (· != ip) }
  | .addIso .ingress ip => { tbl with isolatedIngress := ip :: tbl.isolatedIngress.filter (· != ip) }
  | .delIso .egress ip => { tbl with isolatedEgress := tbl.isolatedEgress.filter (· != ip) }
  | .delIso .ingress ip => { tbl with isolatedIngress := tbl.isolatedIngress.filter (· != ip) }

def applyPolicyBatch (tbl : PolicyTable) (ops : List PolicyOp) : PolicyTable :=
  ops.foldl applyPolicyOp tbl

private theorem lookupPolicyMap_filter_ne (m : List (PolicyKey × PolicyAction)) (k key : PolicyKey) :
    lookupPolicyMap (m.filter (fun (ek, _) => ek != k)) key =
      if key = k then none else lookupPolicyMap m key := by
  induction m with
  | nil => simp [lookupPolicyMap]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ea⟩
    by_cases hek : ek = k
    · subst hek
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih, lookupPolicyMap]
      by_cases hkk : key = ek
      · subst hkk; simp
      · have hne : ek ≠ key := Ne.symm hkk
        simp [hkk, hne]
    · have hb : (ek != k) = true := bne_iff_ne.mpr hek
      simp only [List.filter_cons, hb, ↓reduceIte, lookupPolicyMap, ih]
      by_cases hke : ek = key
      · subst hke
        have hne : ek ≠ k := hek
        simp [hne]
      · simp [hke]

theorem lookupPolicyMap_applyMapOp (m : List (PolicyKey × PolicyAction)) (k key : PolicyKey)
    (act : Option PolicyAction) :
    lookupPolicyMap (applyMapOp m k act) key =
      if key = k then act else lookupPolicyMap m key := by
  unfold applyMapOp
  cases act with
  | none => exact lookupPolicyMap_filter_ne m k key
  | some a =>
    simp only [lookupPolicyMap]
    by_cases hk : k = key
    · subst hk; simp
    · have hne : key ≠ k := Ne.symm hk
      simp [hk, hne, lookupPolicyMap_filter_ne]

open Classical in
private theorem apply_map_dels (m oldM newM : List (PolicyKey × PolicyAction)) (key : PolicyKey) :
    lookupPolicyMap
      (oldM.foldl (fun acc (k, a) =>
        if lookupPolicyMap newM k = some a then acc else applyMapOp acc k none) m) key =
      if ∃ a, (key, a) ∈ oldM ∧ lookupPolicyMap newM key ≠ some a then none else lookupPolicyMap m key := by
  induction oldM generalizing m with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [List.foldl_cons, List.mem_cons]
    split
    · rename_i heq
      rw [ih]
      by_cases hk : key = k
      · subst hk; simp [heq]
      · simp [hk]
    · rename_i hne
      rw [ih, lookupPolicyMap_applyMapOp]
      by_cases hk : key = k
      · subst hk
        simp [hne]
      · simp [hk]

private theorem apply_map_adds (m oldM newM : List (PolicyKey × PolicyAction)) (key : PolicyKey) :
    lookupPolicyMap
      (newM.foldl (fun acc (k, a) =>
        if lookupPolicyMap oldM k = some a then acc else applyMapOp acc k (some a)) m) key =
      match newM.reverse.find? (fun (k, a) => k == key && !(lookupPolicyMap oldM k == some a)) with
      | some (_, a) => some a
      | none => lookupPolicyMap m key := by
  induction newM generalizing m with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [List.foldl_cons, List.reverse_cons, List.find?_append]
    split
    · rename_i heq
      rw [ih]
      cases h : tl.reverse.find? (fun (k, a) => k == key && !(lookupPolicyMap oldM k == some a)) with
      | some p => simp
      | none =>
        by_cases hk : k = key
        · subst hk; simp [heq]
        · simp [beq_false_of_ne hk]
    · rename_i hne
      rw [ih, lookupPolicyMap_applyMapOp]
      cases h : tl.reverse.find? (fun (k, a) => k == key && !(lookupPolicyMap oldM k == some a)) with
      | some p => simp
      | none =>
        by_cases hk : key = k
        · subst hk; simp [hne]
        · have hne' : k ≠ key := Ne.symm hk
          simp [hk, beq_false_of_ne hne']

private theorem apply_map_ops_preserves_other
    (ops : List PolicyOp) (tbl : PolicyTable) (tier : PolicyTier) (dir : PolicyDirection)
    (h : ∀ op ∈ ops, match op with
      | .addRule t d _ _ => ¬ (t = tier ∧ d = dir)
      | .delRule t d _ => ¬ (t = tier ∧ d = dir)
      | _ => True) :
    (match tier, dir with
      | .admin, .egress => (applyPolicyBatch tbl ops).adminEgress = tbl.adminEgress
      | .admin, .ingress => (applyPolicyBatch tbl ops).adminIngress = tbl.adminIngress
      | .networkPolicy, .egress => (applyPolicyBatch tbl ops).npEgress = tbl.npEgress
      | .networkPolicy, .ingress => (applyPolicyBatch tbl ops).npIngress = tbl.npIngress
      | .baseline, .egress => (applyPolicyBatch tbl ops).baselineEgress = tbl.baselineEgress
      | .baseline, .ingress => (applyPolicyBatch tbl ops).baselineIngress = tbl.baselineIngress) := by
  induction ops generalizing tbl with
  | nil => cases tier <;> cases dir <;> rfl
  | cons op rest ih =>
    have hop := h op (by simp)
    have hrest : ∀ o ∈ rest, match o with
      | .addRule t d _ _ => ¬ (t = tier ∧ d = dir)
      | .delRule t d _ => ¬ (t = tier ∧ d = dir)
      | _ => True := fun o ho => h o (by simp [ho])
    have hstep := ih (applyPolicyOp tbl op) hrest
    cases op with
    | addRule t d _ _ => cases t <;> cases d <;> cases tier <;> cases dir <;> simp_all [applyPolicyBatch, applyPolicyOp]
    | delRule t d _ => cases t <;> cases d <;> cases tier <;> cases dir <;> simp_all [applyPolicyBatch, applyPolicyOp]
    | addIso d _ => cases d <;> cases tier <;> cases dir <;> simp_all [applyPolicyBatch, applyPolicyOp]
    | delIso d _ => cases d <;> cases tier <;> cases dir <;> simp_all [applyPolicyBatch, applyPolicyOp]
private theorem apply_iso_ops_preserves_other
    (ops : List PolicyOp) (tbl : PolicyTable) (dir : PolicyDirection)
    (h : ∀ op ∈ ops, match op with
      | .addIso d _ => d ≠ dir
      | .delIso d _ => d ≠ dir
      | _ => True) :
    (match dir with
      | .egress => (applyPolicyBatch tbl ops).isolatedEgress = tbl.isolatedEgress
      | .ingress => (applyPolicyBatch tbl ops).isolatedIngress = tbl.isolatedIngress) := by
  induction ops generalizing tbl with
  | nil => cases dir <;> rfl
  | cons op rest ih =>
    have hop := h op (by simp)
    have hrest : ∀ o ∈ rest, match o with
      | .addIso d _ => d ≠ dir
      | .delIso d _ => d ≠ dir
      | _ => True := fun o ho => h o (by simp [ho])
    have hstep := ih (applyPolicyOp tbl op) hrest
    cases op with
    | addRule t d _ _ => cases t <;> cases d <;> cases dir <;> simp_all [applyPolicyBatch, applyPolicyOp]
    | delRule t d _ => cases t <;> cases d <;> cases dir <;> simp_all [applyPolicyBatch, applyPolicyOp]
    | addIso d _ => cases d <;> cases dir <;> simp_all [applyPolicyBatch, applyPolicyOp]
    | delIso d _ => cases d <;> cases dir <;> simp_all [applyPolicyBatch, applyPolicyOp]
private def getTierMap (tbl : PolicyTable) (tier : PolicyTier) (dir : PolicyDirection) :
    List (PolicyKey × PolicyAction) :=
  match tier, dir with
  | .admin, .egress => tbl.adminEgress
  | .admin, .ingress => tbl.adminIngress
  | .networkPolicy, .egress => tbl.npEgress
  | .networkPolicy, .ingress => tbl.npIngress
  | .baseline, .egress => tbl.baselineEgress
  | .baseline, .ingress => tbl.baselineIngress

private def getIso (tbl : PolicyTable) (dir : PolicyDirection) : List IpAddr :=
  match dir with
  | .egress => tbl.isolatedEgress
  | .ingress => tbl.isolatedIngress

private def MapWF (m : List (PolicyKey × PolicyAction)) : Prop :=
  ∀ k a, (k, a) ∈ m ↔ lookupPolicyMap m k = some a

private theorem compileTier_wf (rules : List PolicyRule) (tier : PolicyTier) (dir : PolicyDirection) :
    MapWF (compileTier rules tier dir) := by
  intro k a
  rw [lookup_compileTier]
  unfold compileTier
  constructor
  · intro hmem
    rcases List.mem_filterMap.mp hmem with ⟨k', _, hval⟩
    cases hev : evalTierSpec rules tier dir k' with
    | none => simp [hev] at hval
    | some a' =>
      simp [hev] at hval
      rcases hval with ⟨rfl, rfl⟩
      exact hev
  · intro hev
    apply List.mem_filterMap.mpr
    refine ⟨k, ?_, by simp [hev]⟩
    rw [List.mem_eraseDups]
    by_cases hmem : k ∈ (rules.filter (fun r => r.tier = tier ∧ r.direction = dir)).map (fun r => r.key)
    · exact hmem
    · exfalso
      have hnone : bestRuleInTier rules tier dir k = none := by
        apply foldl_bestRule_none_of_not_mem
        intro r hr ⟨ht, hd, hk⟩
        exact hmem (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true ⟨ht, hd⟩⟩, hk⟩)
      simp [evalTierSpec, hnone] at hev

private theorem applyPolicyBatch_append (tbl : PolicyTable) (xs ys : List PolicyOp) :
    applyPolicyBatch tbl (xs ++ ys) = applyPolicyBatch (applyPolicyBatch tbl xs) ys := by
  simp [applyPolicyBatch, List.foldl_append]

private theorem getTierMap_apply_dels (tier : PolicyTier) (dir : PolicyDirection)
    (xs newM : List (PolicyKey × PolicyAction)) (tbl : PolicyTable) :
    getTierMap (applyPolicyBatch tbl
      (xs.filterMap (fun (k, a) => if lookupPolicyMap newM k = some a then none else some (.delRule tier dir k))))
      tier dir =
    xs.foldl (fun acc (k, a) =>
      if lookupPolicyMap newM k = some a then acc else applyMapOp acc k none) (getTierMap tbl tier dir) := by
  induction xs generalizing tbl with
  | nil => simp [applyPolicyBatch]
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [List.filterMap_cons, List.foldl_cons]
    by_cases hc : lookupPolicyMap newM k = some a
    · simp only [hc, ↓reduceIte]; exact ih tbl
    · simp only [hc, ↓reduceIte, applyPolicyBatch, List.foldl_cons]
      rw [show List.foldl applyPolicyOp (applyPolicyOp tbl (.delRule tier dir k)) _ =
          applyPolicyBatch (applyPolicyOp tbl (.delRule tier dir k)) _ from rfl]
      rw [ih]
      cases tier <;> cases dir <;> rfl
private theorem getTierMap_apply_adds (tier : PolicyTier) (dir : PolicyDirection)
    (xs oldM : List (PolicyKey × PolicyAction)) (tbl : PolicyTable) :
    getTierMap (applyPolicyBatch tbl
      (xs.filterMap (fun (k, a) => if lookupPolicyMap oldM k = some a then none else some (.addRule tier dir k a))))
      tier dir =
    xs.foldl (fun acc (k, a) =>
      if lookupPolicyMap oldM k = some a then acc else applyMapOp acc k (some a)) (getTierMap tbl tier dir) := by
  induction xs generalizing tbl with
  | nil => simp [applyPolicyBatch]
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [List.filterMap_cons, List.foldl_cons]
    by_cases hc : lookupPolicyMap oldM k = some a
    · simp only [hc, ↓reduceIte]; exact ih tbl
    · simp only [hc, ↓reduceIte, applyPolicyBatch, List.foldl_cons]
      rw [show List.foldl applyPolicyOp (applyPolicyOp tbl (.addRule tier dir k a)) _ =
          applyPolicyBatch (applyPolicyOp tbl (.addRule tier dir k a)) _ from rfl]
      rw [ih]
      cases tier <;> cases dir <;> rfl
private theorem foldl_adds_preserves_of_forall_ne (xs oldM m : List (PolicyKey × PolicyAction))
    (key : PolicyKey) (h : ∀ k a, (k, a) ∈ xs → k = key → lookupPolicyMap oldM k = some a) :
    lookupPolicyMap
      (xs.foldl (fun acc (k, a) =>
        if lookupPolicyMap oldM k = some a then acc else applyMapOp acc k (some a)) m) key =
      lookupPolicyMap m key := by
  induction xs generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [List.foldl_cons]
    have htl : ∀ k' a', (k', a') ∈ tl → k' = key → lookupPolicyMap oldM k' = some a' :=
      fun k' a' hmem hk => h k' a' (by simp [hmem]) hk
    split
    · exact ih m htl
    · rename_i hne
      rw [ih _ htl, lookupPolicyMap_applyMapOp]
      by_cases hk : key = k
      · exfalso; exact hne (h k a (by simp) hk.symm)
      · simp [hk]

private theorem foldl_adds_sets_of_mem (xs oldM m : List (PolicyKey × PolicyAction))
    (key : PolicyKey) (a : PolicyAction)
    (hmem : (key, a) ∈ xs)
    (huniq : ∀ a', (key, a') ∈ xs → a' = a)
    (hne : lookupPolicyMap oldM key ≠ some a) :
    lookupPolicyMap
      (xs.foldl (fun acc (k, a') =>
        if lookupPolicyMap oldM k = some a' then acc else applyMapOp acc k (some a')) m) key =
      some a := by
  induction xs generalizing m with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, a'⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      simp only [hne, ↓reduceIte]
      by_cases hmore : (key, a) ∈ tl
      · exact ih _ hmore (fun a'' hm => huniq a'' (by simp [hm]))
      · rw [foldl_adds_preserves_of_forall_ne]
        · simp [lookupPolicyMap_applyMapOp]
        · intro k' a'' hm hk
          subst hk
          have ha : a'' = a := huniq a'' (by simp [hm])
          subst ha
          exact False.elim (hmore hm)
    · split
      · exact ih m htl (fun a'' hm => huniq a'' (by simp [hm]))
      · exact ih _ htl (fun a'' hm => huniq a'' (by simp [hm]))

private theorem apply_planMapDiff_lookup (tier : PolicyTier) (dir : PolicyDirection)
    (tbl : PolicyTable) (newM : List (PolicyKey × PolicyAction)) (key : PolicyKey)
    (hOld : MapWF (getTierMap tbl tier dir)) (hNew : MapWF newM) :
    lookupPolicyMap
      (getTierMap (applyPolicyBatch tbl (planMapDiff tier dir (getTierMap tbl tier dir) newM)) tier dir) key =
      lookupPolicyMap newM key := by
  unfold planMapDiff
  rw [applyPolicyBatch_append, getTierMap_apply_adds, getTierMap_apply_dels]
  let oldM := getTierMap tbl tier dir
  cases hnew : lookupPolicyMap newM key with
  | none =>
    rw [foldl_adds_preserves_of_forall_ne]
    · rw [apply_map_dels]
      cases hold : lookupPolicyMap oldM key with
      | none => simp
      | some a =>
        have hmem : (key, a) ∈ oldM := (hOld key a).mpr hold
        have hex : ∃ a', (key, a') ∈ getTierMap tbl tier dir ∧ lookupPolicyMap newM key ≠ some a' :=
          ⟨a, hmem, by simp [hnew]⟩
        split
        · rfl
        · contradiction
    · intro k' a' hm hk
      subst hk
      have := (hNew k' a').mp hm
      simp [hnew] at this
  | some a =>
    by_cases hold : lookupPolicyMap oldM key = some a
    · rw [foldl_adds_preserves_of_forall_ne]
      · rw [apply_map_dels]
        have hno : ¬ ∃ a', (key, a') ∈ getTierMap tbl tier dir ∧ lookupPolicyMap newM key ≠ some a' := by
          rintro ⟨a', hm, hneq⟩
          have h1 := (hOld key a').mp hm
          rw [hold] at h1
          cases h1
          exact hneq hnew
        split
        · contradiction
        · exact hold
      · intro k' a' hm hk
        subst hk
        have h1 := (hNew k' a').mp hm
        rw [hnew] at h1
        cases h1
        exact hold
    · apply foldl_adds_sets_of_mem _ _ _ key a
      · exact (hNew key a).mpr hnew
      · intro a' hm
        have h1 := (hNew key a').mp hm
        rw [hnew] at h1
        exact Option.some.inj h1.symm
      · exact hold

private theorem mem_apply_iso_adds (dir : PolicyDirection) (xs oldI : List IpAddr)
    (tbl : PolicyTable) (ip : IpAddr) :
    ip ∈ getIso (applyPolicyBatch tbl
      (xs.filterMap (fun x => if oldI.contains x then none else some (.addIso dir x)))) dir ↔
    (ip ∈ xs ∧ !oldI.contains ip) ∨ ip ∈ getIso tbl dir := by
  induction xs generalizing tbl with
  | nil => simp [applyPolicyBatch]
  | cons x rest ih =>
    simp only [List.filterMap_cons, List.mem_cons]
    by_cases hcon : oldI.contains x = true
    · simp only [hcon, ↓reduceIte]
      rw [ih]
      constructor
      · rintro (⟨hr, hn⟩ | hcur)
        · exact Or.inl ⟨Or.inr hr, hn⟩
        · exact Or.inr hcur
      · rintro (⟨rfl | hr, hn⟩ | hcur)
        · simp at hn; exact False.elim (hn (List.contains_iff_mem.mp hcon))
        · exact Or.inl ⟨hr, hn⟩
        · exact Or.inr hcur
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte, applyPolicyBatch, List.foldl_cons]
      rw [show List.foldl applyPolicyOp (applyPolicyOp tbl (.addIso dir x)) _ =
          applyPolicyBatch (applyPolicyOp tbl (.addIso dir x)) _ from rfl]
      rw [ih]
      have hstep : ip ∈ getIso (applyPolicyOp tbl (.addIso dir x)) dir ↔ ip = x ∨ ip ∈ getIso tbl dir := by
        cases dir <;> (simp [getIso, applyPolicyOp, List.mem_filter, bne_iff_ne]; by_cases hix : ip = x <;> simp [hix])
      rw [hstep]
      have hnb : (!oldI.contains x) = true := by simp; exact fun h => hcon (List.contains_iff_mem.mpr h)
      constructor
      · rintro (⟨hr, hn⟩ | rfl | hcur)
        · exact Or.inl ⟨Or.inr hr, hn⟩
        · exact Or.inl ⟨Or.inl rfl, hnb⟩
        · exact Or.inr hcur
      · rintro (⟨rfl | hr, hn⟩ | hcur)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨hr, hn⟩
        · exact Or.inr (Or.inr hcur)

private theorem mem_apply_iso_dels (dir : PolicyDirection) (xs newI : List IpAddr)
    (tbl : PolicyTable) (ip : IpAddr) :
    ip ∈ getIso (applyPolicyBatch tbl
      (xs.filterMap (fun x => if newI.contains x then none else some (.delIso dir x)))) dir ↔
    ip ∈ getIso tbl dir ∧ ¬ (ip ∈ xs ∧ !newI.contains ip) := by
  induction xs generalizing tbl with
  | nil => simp [applyPolicyBatch]
  | cons x rest ih =>
    simp only [List.filterMap_cons, List.mem_cons]
    by_cases hcon : newI.contains x = true
    · simp only [hcon, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨hcur, hnot⟩
        refine ⟨hcur, ?_⟩
        rintro ⟨rfl | hr, hn⟩
        · simp at hn; exact False.elim (hn (List.contains_iff_mem.mp hcon))
        · exact hnot ⟨hr, hn⟩
      · rintro ⟨hcur, hnot⟩
        exact ⟨hcur, fun ⟨hr, hn⟩ => hnot ⟨Or.inr hr, hn⟩⟩
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte, applyPolicyBatch, List.foldl_cons]
      rw [show List.foldl applyPolicyOp (applyPolicyOp tbl (.delIso dir x)) _ =
          applyPolicyBatch (applyPolicyOp tbl (.delIso dir x)) _ from rfl]
      rw [ih]
      have hstep : ip ∈ getIso (applyPolicyOp tbl (.delIso dir x)) dir ↔ ip ∈ getIso tbl dir ∧ ip ≠ x := by
        cases dir <;> simp [getIso, applyPolicyOp, List.mem_filter, bne_iff_ne]
      rw [hstep]
      have hnb : (!newI.contains x) = true := by simp; exact fun h => hcon (List.contains_iff_mem.mpr h)
      constructor
      · rintro ⟨⟨hcur, hne⟩, hnot⟩
        refine ⟨hcur, ?_⟩
        rintro ⟨rfl | hr, hn⟩
        · exact hne rfl
        · exact hnot ⟨hr, hn⟩
      · rintro ⟨hcur, hnot⟩
        refine ⟨⟨hcur, fun h => by subst h; exact hnot ⟨Or.inl rfl, hnb⟩⟩,
          fun ⟨hr, hn⟩ => hnot ⟨Or.inr hr, hn⟩⟩

private theorem apply_planIsoDiff_mem (dir : PolicyDirection) (tbl : PolicyTable)
    (newI : List IpAddr) (ip : IpAddr) :
    ip ∈ getIso (applyPolicyBatch tbl (planIsoDiff dir (getIso tbl dir) newI)) dir ↔ ip ∈ newI := by
  unfold planIsoDiff
  rw [applyPolicyBatch_append, mem_apply_iso_dels, mem_apply_iso_adds]
  simp only [Bool.not_eq_true']
  by_cases hnew : ip ∈ newI <;> by_cases hold : ip ∈ getIso tbl dir <;> simp [hnew, hold]

private theorem planMapDiff_mem (tier : PolicyTier) (dir : PolicyDirection)
    (oldM newM : List (PolicyKey × PolicyAction)) (op : PolicyOp)
    (h : op ∈ planMapDiff tier dir oldM newM) :
    (∃ k a, op = .addRule tier dir k a) ∨ (∃ k, op = .delRule tier dir k) := by
  unfold planMapDiff at h
  rcases List.mem_append.mp h with hd | ha
  · rcases List.mem_filterMap.mp hd with ⟨⟨k, a⟩, _, heq⟩
    by_cases hc : lookupPolicyMap newM k = some a
    · simp [hc] at heq
    · simp [hc] at heq; exact Or.inr ⟨k, heq.symm⟩
  · rcases List.mem_filterMap.mp ha with ⟨⟨k, a⟩, _, heq⟩
    by_cases hc : lookupPolicyMap oldM k = some a
    · simp [hc] at heq
    · simp [hc] at heq; exact Or.inl ⟨k, a, heq.symm⟩

private theorem planIsoDiff_mem (dir : PolicyDirection) (oldI newI : List IpAddr) (op : PolicyOp)
    (h : op ∈ planIsoDiff dir oldI newI) :
    (∃ ip, op = .addIso dir ip) ∨ (∃ ip, op = .delIso dir ip) := by
  unfold planIsoDiff at h
  rcases List.mem_append.mp h with ha | hd
  · rcases List.mem_filterMap.mp ha with ⟨ip, _, heq⟩
    simp at heq
    exact Or.inl ⟨ip, heq.2.symm⟩
  · rcases List.mem_filterMap.mp hd with ⟨ip, _, heq⟩
    simp at heq
    exact Or.inr ⟨ip, heq.2.symm⟩
private theorem getTierMap_preserves_of_ne (ops : List PolicyOp) (tbl : PolicyTable)
    (tier : PolicyTier) (dir : PolicyDirection)
    (h : ∀ op ∈ ops, match op with
      | .addRule t d _ _ => ¬ (t = tier ∧ d = dir)
      | .delRule t d _ => ¬ (t = tier ∧ d = dir)
      | _ => True) :
    getTierMap (applyPolicyBatch tbl ops) tier dir = getTierMap tbl tier dir := by
  have hp := apply_map_ops_preserves_other ops tbl tier dir h
  cases tier <;> cases dir <;> exact hp

private theorem getIso_preserves_of_ne (ops : List PolicyOp) (tbl : PolicyTable)
    (dir : PolicyDirection)
    (h : ∀ op ∈ ops, match op with
      | .addIso d _ => d ≠ dir
      | .delIso d _ => d ≠ dir
      | _ => True) :
    getIso (applyPolicyBatch tbl ops) dir = getIso tbl dir := by
  have hp := apply_iso_ops_preserves_other ops tbl dir h
  cases dir <;> exact hp

/-- Helper: applying `planPolicyDiff` yields a table with identical map lookups and isolation sets. -/
private theorem apply_planPolicyDiff_fields (t1 t2 : PolicyTable)
    (h1ae : MapWF t1.adminEgress) (h1ai : MapWF t1.adminIngress)
    (h1ne : MapWF t1.npEgress) (h1ni : MapWF t1.npIngress)
    (h1be : MapWF t1.baselineEgress) (h1bi : MapWF t1.baselineIngress)
    (h2ae : MapWF t2.adminEgress) (h2ai : MapWF t2.adminIngress)
    (h2ne : MapWF t2.npEgress) (h2ni : MapWF t2.npIngress)
    (h2be : MapWF t2.baselineEgress) (h2bi : MapWF t2.baselineIngress)
    (key : PolicyKey) :
    let res := applyPolicyBatch t1 (planPolicyDiff t1 t2)
    lookupPolicyMap res.adminEgress key = lookupPolicyMap t2.adminEgress key ∧
    lookupPolicyMap res.adminIngress key = lookupPolicyMap t2.adminIngress key ∧
    lookupPolicyMap res.npEgress key = lookupPolicyMap t2.npEgress key ∧
    lookupPolicyMap res.npIngress key = lookupPolicyMap t2.npIngress key ∧
    lookupPolicyMap res.baselineEgress key = lookupPolicyMap t2.baselineEgress key ∧
    lookupPolicyMap res.baselineIngress key = lookupPolicyMap t2.baselineIngress key ∧
    (key.srcIp ∈ res.isolatedEgress ↔ key.srcIp ∈ t2.isolatedEgress) ∧
    (key.dstIp ∈ res.isolatedIngress ↔ key.dstIp ∈ t2.isolatedIngress) := by
  let s1 := applyPolicyBatch t1 (planMapDiff .admin .egress t1.adminEgress t2.adminEgress)
  let s2 := applyPolicyBatch s1 (planMapDiff .admin .ingress t1.adminIngress t2.adminIngress)
  let s3 := applyPolicyBatch s2 (planMapDiff .networkPolicy .egress t1.npEgress t2.npEgress)
  let s4 := applyPolicyBatch s3 (planMapDiff .networkPolicy .ingress t1.npIngress t2.npIngress)
  let s5 := applyPolicyBatch s4 (planMapDiff .baseline .egress t1.baselineEgress t2.baselineEgress)
  let s6 := applyPolicyBatch s5 (planMapDiff .baseline .ingress t1.baselineIngress t2.baselineIngress)
  let s7 := applyPolicyBatch s6 (planIsoDiff .egress t1.isolatedEgress t2.isolatedEgress)
  let s8 := applyPolicyBatch s7 (planIsoDiff .ingress t1.isolatedIngress t2.isolatedIngress)
  have hres : applyPolicyBatch t1 (planPolicyDiff t1 t2) = s8 := by
    unfold planPolicyDiff
    simp only [applyPolicyBatch_append, s1, s2, s3, s4, s5, s6, s7, s8]
  have hmap_ne : ∀ (t t' : PolicyTier) (d d' : PolicyDirection) (m1 m2 : List (PolicyKey × PolicyAction))
      (tbl : PolicyTable), ¬ (t = t' ∧ d = d') →
      getTierMap (applyPolicyBatch tbl (planMapDiff t d m1 m2)) t' d' = getTierMap tbl t' d' := by
    intro t t' d d' m1 m2 tbl hne
    apply getTierMap_preserves_of_ne
    intro op hop
    rcases planMapDiff_mem t d m1 m2 op hop with ⟨k, a, rfl⟩ | ⟨k, rfl⟩ <;> exact hne
  have hiso_map : ∀ (t : PolicyTier) (d d' : PolicyDirection) (i1 i2 : List IpAddr) (tbl : PolicyTable),
      getTierMap (applyPolicyBatch tbl (planIsoDiff d i1 i2)) t d' = getTierMap tbl t d' := by
    intro t d d' i1 i2 tbl
    apply getTierMap_preserves_of_ne
    intro op hop
    rcases planIsoDiff_mem d i1 i2 op hop with ⟨ip, rfl⟩ | ⟨ip, rfl⟩ <;> trivial
  have hmap_iso : ∀ (t : PolicyTier) (d d' : PolicyDirection) (m1 m2 : List (PolicyKey × PolicyAction))
      (tbl : PolicyTable),
      getIso (applyPolicyBatch tbl (planMapDiff t d m1 m2)) d' = getIso tbl d' := by
    intro t d d' m1 m2 tbl
    apply getIso_preserves_of_ne
    intro op hop
    rcases planMapDiff_mem t d m1 m2 op hop with ⟨k, a, rfl⟩ | ⟨k, rfl⟩ <;> trivial
  have hiso_ne : ∀ (d d' : PolicyDirection) (i1 i2 : List IpAddr) (tbl : PolicyTable), d ≠ d' →
      getIso (applyPolicyBatch tbl (planIsoDiff d i1 i2)) d' = getIso tbl d' := by
    intro d d' i1 i2 tbl hne
    apply getIso_preserves_of_ne
    intro op hop
    rcases planIsoDiff_mem d i1 i2 op hop with ⟨ip, rfl⟩ | ⟨ip, rfl⟩ <;> exact hne
  dsimp only
  rw [hres]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change lookupPolicyMap (getTierMap s8 .admin .egress) key = _
    have heq : getTierMap s8 .admin .egress = getTierMap s1 .admin .egress := by
      dsimp only [s8, s7, s6, s5, s4, s3, s2]
      rw [hiso_map, hiso_map, hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide),
          hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide)]
    rw [heq]
    exact apply_planMapDiff_lookup .admin .egress t1 t2.adminEgress key h1ae h2ae
  · change lookupPolicyMap (getTierMap s8 .admin .ingress) key = _
    have hpost : getTierMap s8 .admin .ingress = getTierMap s2 .admin .ingress := by
      dsimp only [s8, s7, s6, s5, s4, s3]
      rw [hiso_map, hiso_map, hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide),
          hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide)]
    have hpre : getTierMap s1 .admin .ingress = t1.adminIngress := by
      dsimp only [s1]; rw [hmap_ne _ _ _ _ _ _ _ (by decide)]; rfl
    rw [hpost]; dsimp only [s2]; rw [← hpre]
    exact apply_planMapDiff_lookup .admin .ingress s1 t2.adminIngress key (by rw [hpre]; exact h1ai) h2ai
  · change lookupPolicyMap (getTierMap s8 .networkPolicy .egress) key = _
    have hpost : getTierMap s8 .networkPolicy .egress = getTierMap s3 .networkPolicy .egress := by
      dsimp only [s8, s7, s6, s5, s4]
      rw [hiso_map, hiso_map, hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide),
          hmap_ne _ _ _ _ _ _ _ (by decide)]
    have hpre : getTierMap s2 .networkPolicy .egress = t1.npEgress := by
      dsimp only [s2, s1]; rw [hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide)]; rfl
    rw [hpost]; dsimp only [s3]; rw [← hpre]
    exact apply_planMapDiff_lookup .networkPolicy .egress s2 t2.npEgress key (by rw [hpre]; exact h1ne) h2ne
  · change lookupPolicyMap (getTierMap s8 .networkPolicy .ingress) key = _
    have hpost : getTierMap s8 .networkPolicy .ingress = getTierMap s4 .networkPolicy .ingress := by
      dsimp only [s8, s7, s6, s5]
      rw [hiso_map, hiso_map, hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide)]
    have hpre : getTierMap s3 .networkPolicy .ingress = t1.npIngress := by
      dsimp only [s3, s2, s1]
      rw [hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide)]; rfl
    rw [hpost]; dsimp only [s4]; rw [← hpre]
    exact apply_planMapDiff_lookup .networkPolicy .ingress s3 t2.npIngress key (by rw [hpre]; exact h1ni) h2ni
  · change lookupPolicyMap (getTierMap s8 .baseline .egress) key = _
    have hpost : getTierMap s8 .baseline .egress = getTierMap s5 .baseline .egress := by
      dsimp only [s8, s7, s6]
      rw [hiso_map, hiso_map, hmap_ne _ _ _ _ _ _ _ (by decide)]
    have hpre : getTierMap s4 .baseline .egress = t1.baselineEgress := by
      dsimp only [s4, s3, s2, s1]
      rw [hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide),
          hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide)]; rfl
    rw [hpost]; dsimp only [s5]; rw [← hpre]
    exact apply_planMapDiff_lookup .baseline .egress s4 t2.baselineEgress key (by rw [hpre]; exact h1be) h2be
  · change lookupPolicyMap (getTierMap s8 .baseline .ingress) key = _
    have hpost : getTierMap s8 .baseline .ingress = getTierMap s6 .baseline .ingress := by
      dsimp only [s8, s7]; rw [hiso_map, hiso_map]
    have hpre : getTierMap s5 .baseline .ingress = t1.baselineIngress := by
      dsimp only [s5, s4, s3, s2, s1]
      rw [hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide),
          hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide), hmap_ne _ _ _ _ _ _ _ (by decide)]; rfl
    rw [hpost]; dsimp only [s6]; rw [← hpre]
    exact apply_planMapDiff_lookup .baseline .ingress s5 t2.baselineIngress key (by rw [hpre]; exact h1bi) h2bi
  · change key.srcIp ∈ getIso s8 .egress ↔ _
    have hpost : getIso s8 .egress = getIso s7 .egress := by
      dsimp only [s8]; rw [hiso_ne _ _ _ _ _ (by decide)]
    have hpre : getIso s6 .egress = t1.isolatedEgress := by
      dsimp only [s6, s5, s4, s3, s2, s1]
      rw [hmap_iso, hmap_iso, hmap_iso, hmap_iso, hmap_iso, hmap_iso]; rfl
    rw [hpost]; dsimp only [s7]; rw [← hpre]
    exact apply_planIsoDiff_mem .egress s6 t2.isolatedEgress key.srcIp
  · change key.dstIp ∈ getIso s8 .ingress ↔ _
    have hpre : getIso s7 .ingress = t1.isolatedIngress := by
      dsimp only [s7, s6, s5, s4, s3, s2, s1]
      rw [hiso_ne _ _ _ _ _ (by decide), hmap_iso, hmap_iso, hmap_iso, hmap_iso, hmap_iso, hmap_iso]; rfl
    dsimp only [s8]; rw [← hpre]
    exact apply_planIsoDiff_mem .ingress s7 t2.isolatedIngress key.dstIp
/-- Main incremental diff theorem: applying `planPolicyDiff` to `compilePolicy s1`
    evaluates identically to `evalPolicySpec s2` for every packet. -/
theorem policy_diff_equiv (s1 s2 : PolicySnapshot) (key : PolicyKey) :
    evalPolicyNft (applyPolicyBatch (compilePolicy s1) (planPolicyDiff (compilePolicy s1) (compilePolicy s2))) key =
      evalPolicySpec s2 key := by
  rw [← policy_compiler_correct s2 key]
  have hf := apply_planPolicyDiff_fields (compilePolicy s1) (compilePolicy s2)
    (compileTier_wf s1.rules .admin .egress) (compileTier_wf s1.rules .admin .ingress)
    (compileTier_wf s1.rules .networkPolicy .egress) (compileTier_wf s1.rules .networkPolicy .ingress)
    (compileTier_wf s1.rules .baseline .egress) (compileTier_wf s1.rules .baseline .ingress)
    (compileTier_wf s2.rules .admin .egress) (compileTier_wf s2.rules .admin .ingress)
    (compileTier_wf s2.rules .networkPolicy .egress) (compileTier_wf s2.rules .networkPolicy .ingress)
    (compileTier_wf s2.rules .baseline .egress) (compileTier_wf s2.rules .baseline .ingress)
    key
  rcases hf with ⟨hae, hai, hne, hni, hbe, hbi, hie, hii⟩
  have hisoe : isIsolated (applyPolicyBatch (compilePolicy s1) (planPolicyDiff (compilePolicy s1) (compilePolicy s2))).isolatedEgress .egress key =
      isIsolated (compilePolicy s2).isolatedEgress .egress key := by
    simp [isIsolated, hie]
  have hisoi : isIsolated (applyPolicyBatch (compilePolicy s1) (planPolicyDiff (compilePolicy s1) (compilePolicy s2))).isolatedIngress .ingress key =
      isIsolated (compilePolicy s2).isolatedIngress .ingress key := by
    simp [isIsolated, hii]
  unfold evalPolicyNft evalPolicyDirNft
  simp only [hae, hai, hne, hni, hbe, hbi, hisoe, hisoi]

end XProxy
