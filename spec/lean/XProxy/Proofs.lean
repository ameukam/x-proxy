import XProxy.K8sSpec
import XProxy.NftablesSem
import XProxy.Compiler

namespace XProxy

/-! ### Theorem 1: Netfilter Hook Priority Ordering -/

theorem priority_ordering_valid :
    prioFirewall < prioDnat ∧ prioDnat < prioFilter ∧ prioFilter < prioSrcnat := by
  decide

/-! ### General Finite-Map and Finite-Set Lemmas -/

section ContainerLemmas

variable {K V : Type} [BEq K] [LawfulBEq K]

omit [LawfulBEq K] in
theorem lookupMap_append (m1 m2 : List (K × V)) (k : K) :
    lookupMap (m1 ++ m2) k =
      match lookupMap m1 k with
      | some v => some v
      | none => lookupMap m2 k := by
  induction m1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.cons_append, lookupMap]
    by_cases h : (k' == k) = true
    · simp [h]
    · simp [h, ih]

theorem lookupMap_eq_none_iff (m : List (K × V)) (k : K) :
    lookupMap m k = none ↔ ∀ p ∈ m, p.1 ≠ k := by
  induction m with
  | nil => simp [lookupMap]
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [lookupMap, List.mem_cons]
    by_cases h : k' = k
    · subst h
      simp
    · have hbeq : (k' == k) = false := beq_false_of_ne h
      simp [hbeq, ih, h]

theorem lookupMap_mem_of_some {m : List (K × V)} {k : K} {v : V}
    (h : lookupMap m k = some v) : (k, v) ∈ m := by
  induction m with
  | nil => simp [lookupMap] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [lookupMap] at h
    by_cases heq : (k' == k) = true
    · simp [heq] at h
      have hk : k' = k := eq_of_beq heq
      subst hk; subst h
      exact List.mem_cons_self
    · simp [heq] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookupMap_filter_of_noDup [BEq V] [LawfulBEq V]
    {m : List (K × V)} (hnd : NoDupKeys m) (oldVal : Option V) (k : K) {v : V}
    (h : lookupMap m k = some v) :
    lookupMap (m.filter (fun p => if p.1 == k then oldVal != some p.2 else true)) k =
      if oldVal == some v then none else some v := by
  induction m with
  | nil => simp [lookupMap] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hfresh, hnd_tl⟩
    simp only [lookupMap] at h
    by_cases hk : k' = k
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have htl_none :
          lookupMap (tl.filter (fun p => if p.1 == k' then oldVal != some p.2 else true)) k' = none := by
        rw [lookupMap_eq_none_iff]
        intro p hp
        exact hfresh p (List.mem_filter.mp hp).1
      rw [List.filter_cons]
      simp only [beq_self_eq_true, ↓reduceIte, bne]
      cases hEq : (oldVal == some v')
      · simp [lookupMap]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact htl_none
    · have hbeq : (k' == k) = false := beq_false_of_ne hk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      rw [List.filter_cons]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, lookupMap]
      exact ih hnd_tl h

theorem lookupMap_filter_pred_eq {m : List (K × V)} (P Q : K × V → Bool) (k : K)
    (hagree : ∀ p ∈ m, p.1 = k → P p = Q p) :
    lookupMap (m.filter P) k = lookupMap (m.filter Q) k := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    have ih' := ih (fun p hp hk => hagree p (List.mem_cons_of_mem _ hp) hk)
    by_cases hk : k' = k
    · subst hk
      have hpq : P (k', v') = Q (k', v') := hagree (k', v') List.mem_cons_self rfl
      simp only [List.filter_cons, hpq]
      cases Q (k', v')
      · exact ih'
      · simp [lookupMap]
    · have hbeq : (k' == k) = false := beq_false_of_ne hk
      simp only [List.filter_cons]
      cases P (k', v') <;> cases Q (k', v') <;> simp [lookupMap, hbeq, ih']

theorem lookupMap_remove_self (m : List (K × V)) (k : K) :
    lookupMap (removeMap m k) k = none := by
  rw [lookupMap_eq_none_iff]
  intro p hp
  simp only [removeMap, List.mem_filter, Bool.not_eq_true'] at hp
  intro heq
  have : (p.1 == k) = true := beq_iff_eq.mpr heq
  rw [this] at hp
  exact Bool.noConfusion hp.2

theorem lookupMap_remove_ne (m : List (K × V)) {k k' : K} (hne : k ≠ k') :
    lookupMap (removeMap m k) k' = lookupMap m k' := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    change lookupMap (List.filter (fun p => !(p.1 == k)) ((k1, v1) :: tl)) k' = lookupMap ((k1, v1) :: tl) k'
    rw [List.filter_cons]
    by_cases h1 : k1 = k
    · subst h1
      have hbeq1 : (k1 == k1) = true := beq_self_eq_true k1
      have hbeq2 : (k1 == k') = false := beq_false_of_ne hne
      simp only [hbeq1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lookupMap, hbeq2]
      exact ih
    · have hbeq1 : (k1 == k) = false := beq_false_of_ne h1
      simp only [hbeq1, Bool.not_false, ↓reduceIte, lookupMap]
      by_cases h2 : (k1 == k') = true
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem lookupMap_upsert_self (m : List (K × V)) (k : K) (v : V) :
    lookupMap (upsertMap m k v) k = some v := by
  simp [upsertMap, lookupMap]

theorem lookupMap_upsert_ne (m : List (K × V)) {k k' : K} (v : V) (hne : k ≠ k') :
    lookupMap (upsertMap m k v) k' = lookupMap m k' := by
  have hbeq : (k == k') = false := beq_false_of_ne hne
  simp [upsertMap, lookupMap, hbeq, lookupMap_remove_ne m hne]

theorem foldl_removeMap_lookup (keys : List K) (m : List (K × V)) (k : K) :
    lookupMap (keys.foldl removeMap m) k =
      if keys.contains k then none else lookupMap m k := by
  induction keys generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.contains_cons]
    rw [ih]
    by_cases hx : x = k
    · subst hx
      simp [lookupMap_remove_self]
    · have hbeq : (k == x) = false := beq_false_of_ne (Ne.symm hx)
      simp [hbeq, lookupMap_remove_ne m hx]

theorem foldl_upsertMap_lookup (entries : List (K × V)) (m : List (K × V)) (k : K) :
    lookupMap (entries.foldl (fun acc p => upsertMap acc p.1 p.2) m) k =
      match lookupMap entries.reverse k with
      | some v => some v
      | none => lookupMap m k := by
  induction entries generalizing m with
  | nil => simp [lookupMap]
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    simp only [List.foldl_cons, List.reverse_cons]
    rw [ih, lookupMap_append]
    cases htl : lookupMap tl.reverse k with
    | some v' => rfl
    | none =>
      simp only [lookupMap]
      by_cases hx : x = k
      · subst hx
        simp [lookupMap_upsert_self]
      · have hbeq : (x == k) = false := beq_false_of_ne hx
        simp [hbeq, lookupMap_upsert_ne m v hx]

theorem applyDiffMap_lookup [BEq V] [LawfulBEq V]
    (oldMap newMap : List (K × V)) (hnd : NoDupKeys newMap) (k : K) :
    let dels := (oldMap.filter (fun p => (lookupMap newMap p.1).isNone)).map Prod.fst
    let adds := newMap.reverse.filter (fun p => lookupMap oldMap p.1 != some p.2)
    let afterDel := dels.foldl removeMap oldMap
    let afterAdd := adds.foldl (fun acc p => upsertMap acc p.1 p.2) afterDel
    lookupMap afterAdd k = lookupMap newMap k := by
  intro dels adds afterDel afterAdd
  have hrev : adds.reverse = newMap.filter (fun p => lookupMap oldMap p.1 != some p.2) := by
    simp [adds, List.filter_reverse]
  rw [show lookupMap afterAdd k = _ from foldl_upsertMap_lookup adds afterDel k]
  rw [hrev]
  rw [show lookupMap afterDel k = _ from foldl_removeMap_lookup dels oldMap k]
  cases hnew : lookupMap newMap k with
  | none =>
    have hfilt_none : lookupMap (newMap.filter (fun p => lookupMap oldMap p.1 != some p.2)) k = none := by
      rw [lookupMap_eq_none_iff]
      intro p hp
      exact (lookupMap_eq_none_iff newMap k).mp hnew p (List.mem_filter.mp hp).1
    rw [hfilt_none]
    cases hold : lookupMap oldMap k with
    | none => simp
    | some v0 =>
      have hmem0 : (k, v0) ∈ oldMap := lookupMap_mem_of_some hold
      have hdel_mem : k ∈ dels :=
        List.mem_map.mpr ⟨(k, v0), List.mem_filter.mpr ⟨hmem0, by simp [hnew]⟩, rfl⟩
      have hdel_c : dels.contains k = true := List.contains_iff_mem.mpr hdel_mem
      rw [hdel_c]
      rfl
  | some v =>
    have hnot_del : dels.contains k = false := by
      cases hc : dels.contains k with
      | false => rfl
      | true =>
        have hmem : k ∈ dels := List.contains_iff_mem.mp hc
        simp only [dels, List.mem_map, List.mem_filter] at hmem
        rcases hmem with ⟨⟨k', v'⟩, ⟨_, hnone⟩, hk'⟩
        subst hk'
        simp [hnew] at hnone
    rw [hnot_del]
    have hfilt_eq :
        lookupMap (newMap.filter (fun p => lookupMap oldMap p.1 != some p.2)) k =
        lookupMap (newMap.filter (fun p => if p.1 == k then lookupMap oldMap k != some p.2 else true)) k := by
      apply lookupMap_filter_pred_eq
      intro p _ hpk
      subst hpk
      simp
    rw [hfilt_eq, lookupMap_filter_of_noDup hnd (lookupMap oldMap k) k hnew]
    cases hEq : (lookupMap oldMap k == some v)
    · simp
    · have hold_eq : lookupMap oldMap k = some v := eq_of_beq hEq
      simp [hold_eq]

theorem contains_removeSet_self (s : List K) (x : K) :
    (removeSet s x).contains x = false := by
  cases hc : (removeSet s x).contains x with
  | false => rfl
  | true =>
    have hmem : x ∈ removeSet s x := List.contains_iff_mem.mp hc
    simp only [removeSet, List.mem_filter, Bool.not_eq_true'] at hmem
    have : (x == x) = true := beq_self_eq_true x
    rw [this] at hmem
    exact Bool.noConfusion hmem.2

theorem contains_removeSet_ne (s : List K) {x y : K} (hne : x ≠ y) :
    (removeSet s x).contains y = s.contains y := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    change (List.filter (fun z => !(z == x)) (hd :: tl)).contains y = (hd :: tl).contains y
    rw [List.filter_cons]
    by_cases h1 : hd = x
    · subst h1
      have hbeq1 : (hd == hd) = true := beq_self_eq_true hd
      have hbeq2 : (y == hd) = false := beq_false_of_ne (Ne.symm hne)
      simp only [hbeq1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.contains_cons, hbeq2, Bool.false_or]
      exact ih
    · have hbeq1 : (hd == x) = false := beq_false_of_ne h1
      simp only [hbeq1, Bool.not_false, ↓reduceIte, List.contains_cons]
      exact congrArg (fun b => (y == hd) || b) ih

theorem contains_insertSet (s : List K) (x y : K) :
    (insertSet s x).contains y = ((y == x) || s.contains y) := by
  simp only [insertSet, List.contains_cons]
  by_cases h : x = y
  · subst h; simp
  · have hbeq : (y == x) = false := beq_false_of_ne (Ne.symm h)
    simp only [hbeq, Bool.false_or]
    exact contains_removeSet_ne s h

theorem foldl_removeSet_contains (xs s : List K) (y : K) :
    (xs.foldl removeSet s).contains y = (s.contains y && !xs.contains y) := by
  induction xs generalizing s with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.contains_cons]
    rw [ih]
    by_cases h : x = y
    · subst h
      rw [contains_removeSet_self]
      simp
    · have hbeq : (y == x) = false := beq_false_of_ne (Ne.symm h)
      rw [contains_removeSet_ne s h, hbeq]
      simp

theorem foldl_insertSet_contains (xs s : List K) (y : K) :
    (xs.foldl insertSet s).contains y = (xs.contains y || s.contains y) := by
  induction xs generalizing s with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.contains_cons]
    rw [ih, contains_insertSet]
    cases (y == x) <;> cases (tl.contains y) <;> cases (s.contains y) <;> rfl

theorem contains_filter_iff (s : List K) (P : K → Bool) (y : K) :
    (s.filter P).contains y = (s.contains y && P y) := by
  cases hs : s.contains y <;> cases hp : P y
  · simp only [Bool.false_and]
    cases hc : (s.filter P).contains y with
    | false => rfl
    | true =>
      have hmem := (List.mem_filter.mp (List.contains_iff_mem.mp hc)).1
      have hs' := List.contains_iff_mem.mpr hmem
      rw [hs] at hs'; exact Bool.noConfusion hs'
  · simp only [Bool.false_and]
    cases hc : (s.filter P).contains y with
    | false => rfl
    | true =>
      have hmem := (List.mem_filter.mp (List.contains_iff_mem.mp hc)).1
      have hs' := List.contains_iff_mem.mpr hmem
      rw [hs] at hs'; exact Bool.noConfusion hs'
  · simp only [Bool.and_false]
    cases hc : (s.filter P).contains y with
    | false => rfl
    | true =>
      have hp' := (List.mem_filter.mp (List.contains_iff_mem.mp hc)).2
      rw [hp] at hp'; exact Bool.noConfusion hp'
  · simp only [Bool.true_and]
    exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hs, hp⟩)

theorem applyDiffSet_contains (oldSet newSet : List K) (y : K) :
    let dels := oldSet.filter (fun x => !newSet.contains x)
    let adds := newSet.filter (fun x => !oldSet.contains x)
    let afterDel := dels.foldl removeSet oldSet
    let afterAdd := adds.foldl insertSet afterDel
    afterAdd.contains y = newSet.contains y := by
  intro dels adds afterDel afterAdd
  rw [show afterAdd.contains y = _ from foldl_insertSet_contains adds afterDel y]
  rw [show afterDel.contains y = _ from foldl_removeSet_contains dels oldSet y]
  rw [show dels.contains y = _ from contains_filter_iff oldSet (fun x => !newSet.contains x) y]
  rw [show adds.contains y = _ from contains_filter_iff newSet (fun x => !oldSet.contains x) y]
  cases newSet.contains y <;> cases oldSet.contains y <;> rfl

end ContainerLemmas

/-! ### Compiler Characterization Lemmas -/

section CompilerLemmas

theorem lookupMap_buildRingEntries (path : PathKey) (eps : List Endpoint) (startSlot : Nat) (rk : RingKey) :
    lookupMap (buildRingEntries path eps startSlot) rk =
      if rk.path == path then
        if h : startSlot ≤ rk.slot ∧ rk.slot - startSlot < eps.length then
          some (toTarget (eps[rk.slot - startSlot]'h.2))
        else
          none
      else
        none := by
  induction eps generalizing startSlot with
  | nil =>
    simp [buildRingEntries, lookupMap]
  | cons ep rest ih =>
    simp only [buildRingEntries, lookupMap]
    by_cases hp : rk.path = path
    · subst hp
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : startSlot = rk.slot
      · subst hs
        simp
      · have hkne : ({ path := rk.path, slot := startSlot : RingKey } == rk) = false := by
          cases rk; simp [hs]
        simp only [hkne, Bool.false_eq_true, ↓reduceIte, ih, beq_self_eq_true, ↓reduceIte]
        by_cases hle : startSlot ≤ rk.slot
        · have hlt : startSlot + 1 ≤ rk.slot := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle hs)
          have hsub : rk.slot - startSlot = (rk.slot - (startSlot + 1)) + 1 := by omega
          by_cases hlen : rk.slot - (startSlot + 1) < rest.length
          · have hlen' : rk.slot - startSlot < (ep :: rest).length := by simp; omega
            simp only [hlt, hlen, and_self, ↓reduceDIte, hle, hlen']
            congr 1; congr 1
            simp [hsub]
          · have hlen' : ¬ (rk.slot - startSlot < (ep :: rest).length) := by simp; omega
            simp only [hlt, hlen, hle, hlen', and_false, ↓reduceDIte]
        · have hlt : ¬ (startSlot + 1 ≤ rk.slot) := by omega
          simp [hle, hlt]
    · have hne_path : (rk.path == path) = false := beq_false_of_ne hp
      have hkne : ({ path := path, slot := startSlot : RingKey } == rk) = false := by
        apply beq_false_of_ne
        intro heq
        exact hp (congrArg RingKey.path heq).symm
      simp [hkne, ih, hne_path]

theorem find?_eq_none_of_fresh {svcs : List ServiceSpec} {sk : ServiceKey}
    (hfresh : ∀ s ∈ svcs, s.key ≠ sk) :
    svcs.find? (fun s => s.key == sk) = none := by
  induction svcs with
  | nil => rfl
  | cons s rest ih =>
    have hne : s.key ≠ sk := hfresh s List.mem_cons_self
    have hbeq : (s.key == sk) = false := beq_false_of_ne hne
    simp [hbeq, ih (fun s' hs' => hfresh s' (List.mem_cons_of_mem _ hs'))]

theorem lookupMap_compileFirewall {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) (sk : ServiceKey) :
    lookupMap (compileFirewall svcs) sk =
      match svcs.find? (fun s => s.key == sk) with
      | some svc => if svc.sourceRanges.isEmpty then none else some svc.sourceRanges
      | none => none := by
  induction svcs with
  | nil => simp [compileFirewall, lookupMap]
  | cons svc rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileFirewall, List.find?_cons]
    by_cases hk : svc.key = sk
    · have hbeq : (svc.key == sk) = true := beq_iff_eq.mpr hk
      have hrest_none : rest.find? (fun s => s.key == sk) = none :=
        find?_eq_none_of_fresh (fun s hs => by rw [← hk]; exact hfresh s hs)
      by_cases he : svc.sourceRanges.isEmpty
      · simp only [hbeq, he, ↓reduceIte]
        rw [ih huniq_rest, hrest_none]
      · simp [hbeq, he, lookupMap]
    · have hbeq : (svc.key == sk) = false := beq_false_of_ne hk
      by_cases he : svc.sourceRanges.isEmpty
      · simp only [hbeq, he, ↓reduceIte]
        exact ih huniq_rest
      · simp only [hbeq, he, ↓reduceIte, Bool.false_eq_true, lookupMap]
        exact ih huniq_rest

theorem lookupMap_compileAffinityPath (svc : ServiceSpec) (b : Bool) (pk : PathKey) :
    lookupMap (compileAffinityPath svc b) pk =
      if pk.key == svc.key && pk.isExternal == b then
        if (selectEndpoints svc b).isEmpty then none else affinityTimeoutOf svc
      else
        none := by
  unfold compileAffinityPath
  cases hempty : (selectEndpoints svc b).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases haff : affinityTimeoutOf svc with
    | none => simp [lookupMap]
    | some timeout =>
      simp only [lookupMap]
      cases pk with
      | mk k ext =>
        by_cases hk : k = svc.key <;> by_cases he : ext = b
        · subst hk; subst he; simp
        · subst hk
          have hb1 : ({ key := svc.key, isExternal := b : PathKey } == { key := svc.key, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact he (congrArg PathKey.isExternal h').symm
          have hb2 : (ext == b) = false := beq_false_of_ne he
          simp [hb1, hb2]
        · subst he
          have hb1 : ({ key := svc.key, isExternal := ext : PathKey } == { key := k, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact hk (congrArg PathKey.key h').symm
          have hb2 : (k == svc.key) = false := beq_false_of_ne hk
          simp [hb1, hb2]
        · have hb1 : ({ key := svc.key, isExternal := b : PathKey } == { key := k, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact hk (congrArg PathKey.key h').symm
          have hb2 : (k == svc.key) = false := beq_false_of_ne hk
          simp [hb1, hb2]
  · simp [lookupMap]

theorem lookupMap_compileAffinity {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) (pk : PathKey) :
    lookupMap (compileAffinity svcs) pk =
      match svcs.find? (fun s => s.key == pk.key) with
      | some svc => if (selectEndpoints svc pk.isExternal).isEmpty then none else affinityTimeoutOf svc
      | none => none := by
  induction svcs with
  | nil => simp [compileAffinity, lookupMap]
  | cons svc rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileAffinity, List.find?_cons, lookupMap_append, lookupMap_compileAffinityPath]
    by_cases hk : svc.key = pk.key
    · have hbeq1 : (svc.key == pk.key) = true := beq_iff_eq.mpr hk
      have hbeq2 : (pk.key == svc.key) = true := beq_iff_eq.mpr hk.symm
      have hrest_none : rest.find? (fun s => s.key == pk.key) = none :=
        find?_eq_none_of_fresh (fun s hs => by rw [← hk]; exact hfresh s hs)
      rw [ih huniq_rest, hrest_none]
      cases pk.isExternal
      · have hft : (false == true) = false := rfl
        simp only [hbeq1, hbeq2, beq_self_eq_true, hft, Bool.and_self, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
        by_cases he : (selectEndpoints svc false).isEmpty
        · simp [he]
        · simp only [he]
          cases affinityTimeoutOf svc <;> rfl
      · have htf : (true == false) = false := rfl
        simp only [hbeq1, hbeq2, beq_self_eq_true, htf, Bool.and_self, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
        by_cases he : (selectEndpoints svc true).isEmpty
        · simp [he]
        · simp only [he]
          cases affinityTimeoutOf svc <;> rfl
    · have hbeq1 : (svc.key == pk.key) = false := beq_false_of_ne hk
      have hbeq2 : (pk.key == svc.key) = false := beq_false_of_ne (Ne.symm hk)
      simp [hbeq1, hbeq2, ih huniq_rest]

theorem lookupMap_compileSinglePath (svc : ServiceSpec) (b : Bool) (pk : PathKey) :
    lookupMap (compileSinglePath svc b) pk =
      if pk.key == svc.key && pk.isExternal == b then
        match selectEndpoints svc b with
        | [ep] => some (toTarget ep)
        | _ => none
      else
        none := by
  unfold compileSinglePath
  cases h : selectEndpoints svc b with
  | nil => simp [lookupMap]
  | cons ep rest =>
    cases rest with
    | nil =>
      simp only [lookupMap]
      cases pk with
      | mk k ext =>
        by_cases hk : k = svc.key <;> by_cases he : ext = b
        · subst hk; subst he; simp
        · subst hk
          have hb1 : ({ key := svc.key, isExternal := b : PathKey } == { key := svc.key, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact he (congrArg PathKey.isExternal h').symm
          have hb2 : (ext == b) = false := beq_false_of_ne he
          simp [hb1, hb2]
        · subst he
          have hb1 : ({ key := svc.key, isExternal := ext : PathKey } == { key := k, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact hk (congrArg PathKey.key h').symm
          have hb2 : (k == svc.key) = false := beq_false_of_ne hk
          simp [hb1, hb2]
        · have hb1 : ({ key := svc.key, isExternal := b : PathKey } == { key := k, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact hk (congrArg PathKey.key h').symm
          have hb2 : (k == svc.key) = false := beq_false_of_ne hk
          simp [hb1, hb2]
    | cons ep2 rest2 => simp [lookupMap]

theorem lookupMap_compileSingleEp {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) (pk : PathKey) :
    lookupMap (compileSingleEp svcs) pk =
      match svcs.find? (fun s => s.key == pk.key) with
      | some svc =>
        match selectEndpoints svc pk.isExternal with
        | [ep] => some (toTarget ep)
        | _ => none
      | none => none := by
  induction svcs with
  | nil => simp [compileSingleEp, lookupMap]
  | cons svc rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileSingleEp, List.find?_cons, lookupMap_append, lookupMap_compileSinglePath]
    by_cases hk : svc.key = pk.key
    · have hbeq1 : (svc.key == pk.key) = true := beq_iff_eq.mpr hk
      have hbeq2 : (pk.key == svc.key) = true := beq_iff_eq.mpr hk.symm
      have hrest_none : rest.find? (fun s => s.key == pk.key) = none :=
        find?_eq_none_of_fresh (fun s hs => by rw [← hk]; exact hfresh s hs)
      rw [ih huniq_rest, hrest_none]
      cases pk.isExternal
      · simp only [hbeq1, hbeq2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases selectEndpoints svc false with
        | nil => rfl
        | cons a tl => cases tl <;> rfl
      · simp only [hbeq1, hbeq2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases selectEndpoints svc true with
        | nil => rfl
        | cons a tl => cases tl <;> rfl
    · have hbeq1 : (svc.key == pk.key) = false := beq_false_of_ne hk
      have hbeq2 : (pk.key == svc.key) = false := beq_false_of_ne (Ne.symm hk)
      simp [hbeq1, hbeq2, ih huniq_rest]

theorem lookupMap_compileDispatchPath (svc : ServiceSpec) (b : Bool) (pk : PathKey) :
    lookupMap (compileDispatchPath svc b) pk =
      if pk.key == svc.key && pk.isExternal == b then
        match selectEndpoints svc b with
        | _ :: _ :: _ => some (selectEndpoints svc b).length
        | _ => none
      else
        none := by
  unfold compileDispatchPath
  cases h : selectEndpoints svc b with
  | nil => simp [lookupMap]
  | cons ep1 rest1 =>
    cases rest1 with
    | nil => simp [lookupMap]
    | cons ep2 rest2 =>
      simp only [lookupMap]
      cases pk with
      | mk k ext =>
        by_cases hk : k = svc.key <;> by_cases he : ext = b
        · subst hk; subst he; simp
        · subst hk
          have hb1 : ({ key := svc.key, isExternal := b : PathKey } == { key := svc.key, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact he (congrArg PathKey.isExternal h').symm
          have hb2 : (ext == b) = false := beq_false_of_ne he
          simp [hb1, hb2]
        · subst he
          have hb1 : ({ key := svc.key, isExternal := ext : PathKey } == { key := k, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact hk (congrArg PathKey.key h').symm
          have hb2 : (k == svc.key) = false := beq_false_of_ne hk
          simp [hb1, hb2]
        · have hb1 : ({ key := svc.key, isExternal := b : PathKey } == { key := k, isExternal := ext }) = false := by
            apply beq_false_of_ne; intro h'; exact hk (congrArg PathKey.key h').symm
          have hb2 : (k == svc.key) = false := beq_false_of_ne hk
          simp [hb1, hb2]

theorem lookupMap_compileDispatch {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) (pk : PathKey) :
    lookupMap (compileDispatch svcs) pk =
      match svcs.find? (fun s => s.key == pk.key) with
      | some svc =>
        match selectEndpoints svc pk.isExternal with
        | _ :: _ :: _ => some (selectEndpoints svc pk.isExternal).length
        | _ => none
      | none => none := by
  induction svcs with
  | nil => simp [compileDispatch, lookupMap]
  | cons svc rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileDispatch, List.find?_cons, lookupMap_append, lookupMap_compileDispatchPath]
    by_cases hk : svc.key = pk.key
    · have hbeq1 : (svc.key == pk.key) = true := beq_iff_eq.mpr hk
      have hbeq2 : (pk.key == svc.key) = true := beq_iff_eq.mpr hk.symm
      have hrest_none : rest.find? (fun s => s.key == pk.key) = none :=
        find?_eq_none_of_fresh (fun s hs => by rw [← hk]; exact hfresh s hs)
      rw [ih huniq_rest, hrest_none]
      cases pk.isExternal
      · simp only [hbeq1, hbeq2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases selectEndpoints svc false with
        | nil => rfl
        | cons a tl => cases tl <;> rfl
      · simp only [hbeq1, hbeq2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases selectEndpoints svc true with
        | nil => rfl
        | cons a tl => cases tl <;> rfl
    · have hbeq1 : (svc.key == pk.key) = false := beq_false_of_ne hk
      have hbeq2 : (pk.key == svc.key) = false := beq_false_of_ne (Ne.symm hk)
      simp [hbeq1, hbeq2, ih huniq_rest]

theorem lookupMap_compileRingPath (svc : ServiceSpec) (b : Bool) (rk : RingKey) :
    lookupMap (compileRingPath svc b) rk =
      if rk.path.key == svc.key && rk.path.isExternal == b then
        match selectEndpoints svc b with
        | ep1 :: ep2 :: rest =>
          let all := ep1 :: ep2 :: rest
          if hlt : rk.slot < all.length then
            some (toTarget (all[rk.slot]'hlt))
          else
            none
        | _ => none
      else
        none := by
  unfold compileRingPath
  cases h : selectEndpoints svc b with
  | nil => simp [lookupMap]
  | cons ep1 rest1 =>
    cases rest1 with
    | nil => simp [lookupMap]
    | cons ep2 rest2 =>
      rw [lookupMap_buildRingEntries]
      have hp_iff : (rk.path == { key := svc.key, isExternal := b }) = (rk.path.key == svc.key && rk.path.isExternal == b) := by
        cases rk.path; simp [BEq.beq]
      rw [hp_iff]
      by_cases hcond : (rk.path.key == svc.key && rk.path.isExternal == b) = true
      · simp only [hcond, ↓reduceIte, Nat.zero_le, Nat.sub_zero, true_and]
      · simp [hcond]

theorem lookupMap_compileRing {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) (rk : RingKey) :
    lookupMap (compileRing svcs) rk =
      match svcs.find? (fun s => s.key == rk.path.key) with
      | some svc =>
        match selectEndpoints svc rk.path.isExternal with
        | ep1 :: ep2 :: rest =>
          let all := ep1 :: ep2 :: rest
          if hlt : rk.slot < all.length then
            some (toTarget (all[rk.slot]'hlt))
          else
            none
        | _ => none
      | none => none := by
  induction svcs with
  | nil => simp [compileRing, lookupMap]
  | cons svc rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileRing, List.find?_cons, lookupMap_append, lookupMap_compileRingPath]
    by_cases hk : svc.key = rk.path.key
    · have hbeq1 : (svc.key == rk.path.key) = true := beq_iff_eq.mpr hk
      have hbeq2 : (rk.path.key == svc.key) = true := beq_iff_eq.mpr hk.symm
      have hrest_none : rest.find? (fun s => s.key == rk.path.key) = none :=
        find?_eq_none_of_fresh (fun s hs => by rw [← hk]; exact hfresh s hs)
      rw [ih huniq_rest, hrest_none]
      cases rk.path.isExternal
      · have hft : (false == true) = false := rfl
        simp only [hbeq1, hbeq2, beq_self_eq_true, hft, Bool.and_self, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
        cases selectEndpoints svc false with
        | nil => rfl
        | cons ep1 tl =>
          cases tl with
          | nil => rfl
          | cons ep2 rest2 =>
            dsimp only
            by_cases hlt : rk.slot < (ep1 :: ep2 :: rest2).length
            · simp only [hlt, ↓reduceDIte]
            · simp only [hlt, ↓reduceDIte]
      · have htf : (true == false) = false := rfl
        simp only [hbeq1, hbeq2, beq_self_eq_true, htf, Bool.and_self, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
        cases selectEndpoints svc true with
        | nil => rfl
        | cons ep1 tl =>
          cases tl with
          | nil => rfl
          | cons ep2 rest2 =>
            dsimp only
            by_cases hlt : rk.slot < (ep1 :: ep2 :: rest2).length
            · simp only [hlt, ↓reduceDIte]
            · simp only [hlt, ↓reduceDIte]
    · have hbeq1 : (svc.key == rk.path.key) = false := beq_false_of_ne hk
      have hbeq2 : (rk.path.key == svc.key) = false := beq_false_of_ne (Ne.symm hk)
      simp [hbeq1, hbeq2, ih huniq_rest]

theorem contains_compileNoEpDropPath (svc : ServiceSpec) (b : Bool) (pk : PathKey) :
    (compileNoEpDropPath svc b).contains pk =
      ((pk.key == svc.key && pk.isExternal == b) &&
        (selectEndpoints svc b).isEmpty && (activePolicy svc b == .local)) := by
  unfold compileNoEpDropPath
  by_cases hcond : ((selectEndpoints svc b).isEmpty && (activePolicy svc b == .local)) = true
  · simp only [hcond, ↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false]
    have h1 : (selectEndpoints svc b).isEmpty = true := (Bool.and_eq_true _ _).mp hcond |>.1
    have h2 : (activePolicy svc b == .local) = true := (Bool.and_eq_true _ _).mp hcond |>.2
    simp only [h1, h2, Bool.and_true]
    cases pk; simp [BEq.beq]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.contains_nil]
    have hf : ((selectEndpoints svc b).isEmpty && (activePolicy svc b == .local)) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [Bool.and_assoc, hf, Bool.and_false]

theorem contains_compileNoEpDrop {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) (pk : PathKey) :
    (compileNoEpDrop svcs).contains pk =
      match svcs.find? (fun s => s.key == pk.key) with
      | some svc => (selectEndpoints svc pk.isExternal).isEmpty && (activePolicy svc pk.isExternal == .local)
      | none => false := by
  induction svcs with
  | nil => simp [compileNoEpDrop]
  | cons svc rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileNoEpDrop, List.find?_cons, List.contains_append, contains_compileNoEpDropPath]
    by_cases hk : svc.key = pk.key
    · have hbeq1 : (svc.key == pk.key) = true := beq_iff_eq.mpr hk
      have hbeq2 : (pk.key == svc.key) = true := beq_iff_eq.mpr hk.symm
      have hrest_none : rest.find? (fun s => s.key == pk.key) = none :=
        find?_eq_none_of_fresh (fun s hs => by rw [← hk]; exact hfresh s hs)
      rw [ih huniq_rest, hrest_none]
      cases pk.isExternal <;> simp [hbeq1, hbeq2]
    · have hbeq1 : (svc.key == pk.key) = false := beq_false_of_ne hk
      have hbeq2 : (pk.key == svc.key) = false := beq_false_of_ne (Ne.symm hk)
      rw [ih huniq_rest]
      simp [hbeq1, hbeq2]

theorem contains_compileNoEpRejectPath (svc : ServiceSpec) (b : Bool) (pk : PathKey) :
    (compileNoEpRejectPath svc b).contains pk =
      ((pk.key == svc.key && pk.isExternal == b) &&
        (selectEndpoints svc b).isEmpty && (activePolicy svc b == .cluster)) := by
  unfold compileNoEpRejectPath
  by_cases hcond : ((selectEndpoints svc b).isEmpty && (activePolicy svc b == .cluster)) = true
  · simp only [hcond, ↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false]
    have h1 : (selectEndpoints svc b).isEmpty = true := (Bool.and_eq_true _ _).mp hcond |>.1
    have h2 : (activePolicy svc b == .cluster) = true := (Bool.and_eq_true _ _).mp hcond |>.2
    simp only [h1, h2, Bool.and_true]
    cases pk; simp [BEq.beq]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.contains_nil]
    have hf : ((selectEndpoints svc b).isEmpty && (activePolicy svc b == .cluster)) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [Bool.and_assoc, hf, Bool.and_false]

theorem contains_compileNoEpReject {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) (pk : PathKey) :
    (compileNoEpReject svcs).contains pk =
      match svcs.find? (fun s => s.key == pk.key) with
      | some svc => (selectEndpoints svc pk.isExternal).isEmpty && (activePolicy svc pk.isExternal == .cluster)
      | none => false := by
  induction svcs with
  | nil => simp [compileNoEpReject]
  | cons svc rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileNoEpReject, List.find?_cons, List.contains_append, contains_compileNoEpRejectPath]
    by_cases hk : svc.key = pk.key
    · have hbeq1 : (svc.key == pk.key) = true := beq_iff_eq.mpr hk
      have hbeq2 : (pk.key == svc.key) = true := beq_iff_eq.mpr hk.symm
      have hrest_none : rest.find? (fun s => s.key == pk.key) = none :=
        find?_eq_none_of_fresh (fun s hs => by rw [← hk]; exact hfresh s hs)
      rw [ih huniq_rest, hrest_none]
      cases pk.isExternal <;> simp [hbeq1, hbeq2]
    · have hbeq1 : (svc.key == pk.key) = false := beq_false_of_ne hk
      have hbeq2 : (pk.key == svc.key) = false := beq_false_of_ne (Ne.symm hk)
      rw [ih huniq_rest]
      simp [hbeq1, hbeq2]

theorem contains_clusterIpsSet (svcs : List ServiceSpec) (ip : IpAddr) :
    (svcs.map (fun s => s.clusterIp)).contains ip = svcs.any (fun s => s.clusterIp == ip) := by
  induction svcs with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.contains_cons, List.any_cons, ih]
    have hcomm : (ip == s.clusterIp) = (s.clusterIp == ip) := by
      by_cases h : ip = s.clusterIp
      · subst h; simp
      · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    rw [hcomm]

theorem lbChains_contains_of_dispatch {svcs : List ServiceSpec} {pk : PathKey} {k : Nat}
    (h : lookupMap (compileDispatch svcs) pk = some k) :
    (compileLbChains (compileDispatch svcs)).contains k = true := by
  have hmem : (pk, k) ∈ compileDispatch svcs := lookupMap_mem_of_some h
  rw [List.contains_iff_mem]
  exact List.mem_map.mpr ⟨(pk, k), hmem, rfl⟩

theorem targetValidInTable_compile {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap)
    (pk : PathKey) (t : Target) :
    targetValidInTable (compile snap) pk t =
      match snap.services.find? (fun s => s.key == pk.key) with
      | some svc => ((selectEndpoints svc pk.isExternal).map toTarget).contains t
      | none => false := by
  unfold targetValidInTable compile
  dsimp only
  rw [lookupMap_compileSingleEp hwf, lookupMap_compileDispatch hwf]
  cases hfind : snap.services.find? (fun s => s.key == pk.key) with
  | none => rfl
  | some svc =>
    dsimp only
    cases hsel : selectEndpoints svc pk.isExternal with
    | nil => rfl
    | cons ep1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false]
        by_cases h : toTarget ep1 = t
        · subst h; simp
        · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      | cons ep2 rest2 =>
        let all := ep1 :: ep2 :: rest2
        change ringContainsTarget (compileRing snap.services) pk all.length t = (all.map toTarget).contains t
        unfold ringContainsTarget
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, List.contains_iff_mem, List.mem_map]
        constructor
        · intro ⟨s, hs_range, hlookup⟩
          have hs_lt : s < all.length := List.mem_range.mp hs_range
          rw [lookupMap_compileRing hwf] at hlookup
          simp only [hfind, hsel, all, hs_lt, ↓reduceDIte] at hlookup
          have heq : toTarget (all[s]'hs_lt) = t := Option.some.inj (eq_of_beq hlookup)
          exact ⟨all[s]'hs_lt, List.getElem_mem hs_lt, heq⟩
        · intro ⟨ep, hep_mem, hep_eq⟩
          rcases List.mem_iff_getElem.mp hep_mem with ⟨s, hs_lt, hs_eq⟩
          refine ⟨s, List.mem_range.mpr hs_lt, ?_⟩
          rw [lookupMap_compileRing hwf]
          simp only [hfind, hsel, all, hs_lt, ↓reduceDIte]
          rw [hs_eq, hep_eq]
          exact beq_self_eq_true (some t)

end CompilerLemmas

/-! ### Theorem 2: Structural Well-Formedness (No Dangling Chains & Complete Ring Slots) -/

theorem compile_wellFormed_slots {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap)
    {pk : PathKey} {k : Nat} (hdisp : lookupMap (compile snap).dispatchVmap pk = some k) :
    k ≥ 2 ∧
    (compile snap).lbChains.contains k = true ∧
    (∀ s, s < k → (lookupMap (compile snap).epRingMap { path := pk, slot := s }).isSome = true) := by
  have hlb : (compile snap).lbChains.contains k = true := lbChains_contains_of_dispatch hdisp
  simp only [compile] at hdisp ⊢
  rw [lookupMap_compileDispatch hwf] at hdisp
  cases hfind : snap.services.find? (fun s => s.key == pk.key) with
  | none => simp [hfind] at hdisp
  | some svc =>
    simp only [hfind] at hdisp
    cases hsel : selectEndpoints svc pk.isExternal with
    | nil => simp [hsel] at hdisp
    | cons ep1 rest1 =>
      cases rest1 with
      | nil => simp [hsel] at hdisp
      | cons ep2 rest2 =>
        simp only [hsel, Option.some.injEq] at hdisp
        subst hdisp
        refine ⟨by simp, hlb, ?_⟩
        intro s hs
        rw [lookupMap_compileRing hwf]
        simp only [hfind, hsel, hs, ↓reduceDIte, Option.isSome_some]

/-! ### Theorem 3: Exact Slot Bijection (Uniform `numgen random mod k` Distribution) -/

theorem uniform_slot_bijection {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap)
    {svc : ServiceSpec} (hfind : snap.services.find? (fun s => s.key == svc.key) = some svc)
    (isExternal : Bool)
    {ep1 ep2 : Endpoint} {rest : List Endpoint}
    (hsel : selectEndpoints svc isExternal = ep1 :: ep2 :: rest)
    (i : Nat) (hi : i < (ep1 :: ep2 :: rest).length) :
    lookupMap (compile snap).epRingMap { path := { key := svc.key, isExternal := isExternal }, slot := i } =
      some (toTarget ((ep1 :: ep2 :: rest)[i]'hi)) := by
  simp only [compile]
  rw [lookupMap_compileRing hwf]
  simp only [hfind, hsel, hi, ↓reduceDIte]

/-! ### Theorem 4: Control-Plane Pruning Establishes `AffinityValid` -/

theorem pruneAffinity_establishes_valid {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap)
    (aff : AffinityCache) :
    AffinityValid snap (pruneAffinity (compile snap) aff) := by
  intro ak t hlookup
  have hmem : (ak, t) ∈ pruneAffinity (compile snap) aff := lookupMap_mem_of_some hlookup
  unfold pruneAffinity at hmem
  have hpred := (List.mem_filter.mp hmem).2
  have h1 : (lookupMap (compile snap).affinityTimeoutMap { key := ak.key, isExternal := isExternalSrc (compile snap).podCidrsSet ak.srcIp }).isSome = true :=
    (Bool.and_eq_true _ _).mp hpred |>.1
  have h2 : targetValidInTable (compile snap) { key := ak.key, isExternal := isExternalSrc (compile snap).podCidrsSet ak.srcIp } t = true :=
    (Bool.and_eq_true _ _).mp hpred |>.2
  have hpod : (compile snap).podCidrsSet = snap.podCidrs := rfl
  rw [hpod] at h1 h2
  simp only [compile] at h1
  rw [lookupMap_compileAffinity hwf] at h1
  rw [targetValidInTable_compile hwf] at h2
  cases hfind : snap.services.find? (fun s => s.key == ak.key) with
  | none =>
    rw [hfind] at h1
    exact Bool.noConfusion h1
  | some svc =>
    rw [hfind] at h1 h2
    refine ⟨svc, rfl, ?_, List.contains_iff_mem.mp h2⟩
    by_cases hempty : (selectEndpoints svc (isExternalSrc snap.podCidrs ak.srcIp)).isEmpty
    · simp [hempty] at h1
    · simpa [hempty] using h1

/-! ### Theorem 5: Blind O(1) Dataplane Soundness Under `AffinityValid` -/

theorem compile_sound_stateful {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap)
    {aff : AffinityCache} (hinv : AffinityValid snap aff) (rng : Nat) (p : Packet) :
    evalNftStateful (compile snap) aff rng p = k8sRouteStateful snap aff rng p := by
  cases hfind : snap.services.find? (fun s => s.key == p.serviceKey) with
  | none =>
    unfold evalNftStateful k8sRouteStateful
    simp only [compile, lookupMap_compileFirewall hwf, lookupMap_compileAffinity hwf,
      lookupMap_compileSingleEp hwf, lookupMap_compileDispatch hwf,
      contains_compileNoEpDrop hwf, contains_compileNoEpReject hwf,
      contains_clusterIpsSet, hfind]
    simp
  | some svc =>
    unfold evalNftStateful k8sRouteStateful
    simp only [compile, lookupMap_compileFirewall hwf, lookupMap_compileAffinity hwf,
      lookupMap_compileSingleEp hwf, lookupMap_compileDispatch hwf,
      contains_compileNoEpDrop hwf, contains_compileNoEpReject hwf,
      contains_clusterIpsSet, hfind]
    let isExt := isExternalSrc snap.podCidrs p.srcIp
    have hcached_valid : ∀ cached : Target,
        lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } = some cached →
        ((selectEndpoints svc isExt).map toTarget).contains cached = true := by
      intro cached hlk
      rcases hinv { key := p.serviceKey, srcIp := p.srcIp } cached hlk with ⟨svc', hfind', _, hmem'⟩
      rw [hfind] at hfind'
      have heq : svc' = svc := Option.some.inj hfind'.symm
      subst heq
      exact List.contains_iff_mem.mpr hmem'
    have hsel_eq : ∀ eps : List Endpoint, selectEndpoints svc isExt = eps →
        (∀ cached, lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } = some cached →
          (eps.map toTarget).contains cached = true) →
        (match (if eps.isEmpty = true then none else affinityTimeoutOf svc),
               lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
        | some _, some cached =>
          (RoutingOutcome.dnat cached.epIp cached.epPort (needsMasq p.srcIp isExt cached.epIp cached.epIsLocal), aff)
        | _, _ =>
          let recordAffinity (t : Target) : AffinityCache :=
            if (if eps.isEmpty = true then none else affinityTimeoutOf svc).isSome = true then
              upsertMap aff { key := p.serviceKey, srcIp := p.srcIp } t
            else
              aff
          match
            match eps with
            | [ep] => some (toTarget ep)
            | _ => none with
          | some t =>
            (RoutingOutcome.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), recordAffinity t)
          | none =>
            match
              match eps with
              | _ :: _ :: _ => some eps.length
              | _ => none with
            | some k =>
              if (decide (k > 0) && (compileLbChains (compileDispatch snap.services)).contains k) = true then
                match lookupMap (compileRing snap.services) { path := { key := p.serviceKey, isExternal := isExt }, slot := rng % k } with
                | some t =>
                  (RoutingOutcome.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), recordAffinity t)
                | none => (RoutingOutcome.drop, aff)
              else (RoutingOutcome.drop, aff)
            | none =>
              if (eps.isEmpty && activePolicy svc isExt == TrafficPolicy.local) = true then
                (RoutingOutcome.drop, aff)
              else if (eps.isEmpty && activePolicy svc isExt == TrafficPolicy.cluster) = true then
                (RoutingOutcome.reject, aff)
              else if (snap.services.any fun s => s.clusterIp == p.dstIp) = true then
                (RoutingOutcome.reject, aff)
              else if (snap.serviceCidrs.any fun c => c.contains p.dstIp) = true then
                (RoutingOutcome.drop, aff)
              else (RoutingOutcome.pass, aff)) =
        (match eps with
        | [] =>
          match activePolicy svc isExt with
          | .local => (RoutingOutcome.drop, aff)
          | .cluster => (RoutingOutcome.reject, aff)
        | [ep] =>
          let t := toTarget ep
          match affinityTimeoutOf svc with
          | some _ =>
            match lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
            | some cached =>
              if (eps.map toTarget).contains cached = true then
                (RoutingOutcome.dnat cached.epIp cached.epPort (needsMasq p.srcIp isExt cached.epIp cached.epIsLocal), aff)
              else
                (RoutingOutcome.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), upsertMap aff { key := p.serviceKey, srcIp := p.srcIp } t)
            | none =>
              (RoutingOutcome.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), upsertMap aff { key := p.serviceKey, srcIp := p.srcIp } t)
          | none =>
            (RoutingOutcome.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), aff)
        | ep1 :: ep2 :: rest =>
          let all := ep1 :: ep2 :: rest
          have hidx : rng % all.length < all.length := Nat.mod_lt rng (by simp [all])
          let chosen := toTarget (all[rng % all.length]'hidx)
          match affinityTimeoutOf svc with
          | some _ =>
            match lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
            | some cached =>
              if (all.map toTarget).contains cached = true then
                (RoutingOutcome.dnat cached.epIp cached.epPort (needsMasq p.srcIp isExt cached.epIp cached.epIsLocal), aff)
              else
                (RoutingOutcome.dnat chosen.epIp chosen.epPort (needsMasq p.srcIp isExt chosen.epIp chosen.epIsLocal), upsertMap aff { key := p.serviceKey, srcIp := p.srcIp } chosen)
            | none =>
              (RoutingOutcome.dnat chosen.epIp chosen.epPort (needsMasq p.srcIp isExt chosen.epIp chosen.epIsLocal), upsertMap aff { key := p.serviceKey, srcIp := p.srcIp } chosen)
          | none =>
            (RoutingOutcome.dnat chosen.epIp chosen.epPort (needsMasq p.srcIp isExt chosen.epIp chosen.epIsLocal), aff)) := by
      intro eps hsel hcv
      cases eps with
      | nil =>
        cases activePolicy svc isExt <;> simp
      | cons ep1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          cases haff : affinityTimeoutOf svc with
          | none => simp
          | some timeout =>
            cases hlk : lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
            | none => simp
            | some cached =>
              have hc := hcv cached hlk
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
        | cons ep2 rest2 =>
          let all := ep1 :: ep2 :: rest2
          have hpos : 0 < all.length := by simp [all]
          have hlt : rng % all.length < all.length := Nat.mod_lt rng hpos
          have hdisp_eq : lookupMap (compileDispatch snap.services) { key := p.serviceKey, isExternal := isExt } = some all.length := by
            rw [lookupMap_compileDispatch hwf]
            simp [hfind, hsel, all]
          have hlb : (compileLbChains (compileDispatch snap.services)).contains all.length = true :=
            lbChains_contains_of_dispatch hdisp_eq
          have hring : lookupMap (compileRing snap.services) { path := { key := p.serviceKey, isExternal := isExt }, slot := rng % all.length } =
              some (toTarget (all[rng % all.length]'hlt)) := by
            rw [lookupMap_compileRing hwf]
            simp only [hfind, hsel, all, hlt, ↓reduceDIte]
          dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          cases haff : affinityTimeoutOf svc with
          | none =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, hpos, hlb, hring,
              decide_true, Bool.true_and, all]
          | some timeout =>
            cases hlk : lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
            | none =>
              simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some, hpos, hlb, hring,
                decide_true, Bool.true_and, all]
            | some cached =>
              have hc := hcv cached hlk
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hbody := hsel_eq (selectEndpoints svc isExt) rfl hcached_valid
    have hfw :
        (if isExt = true then
          match (if svc.sourceRanges.isEmpty = true then none else some svc.sourceRanges) with
          | some ranges => !sourceAllowed ranges p.srcIp
          | none => false
        else false) = (isExt && !sourceAllowed svc.sourceRanges p.srcIp) := by
      cases isExt
      · rfl
      · cases hr : svc.sourceRanges.isEmpty
        · simp
        · simp [hr, sourceAllowed]
    have hsplit : ∀ (a b : Bool) (x y : RoutingOutcome × AffinityCache), a = b → x = y →
        (if a = true then (RoutingOutcome.drop, aff) else x) = (if b = true then (RoutingOutcome.drop, aff) else y) := by
      intro a b x y hab hxy; rw [hab, hxy]
    exact hsplit _ _ _ _ hfw hbody

theorem empty_affinity_valid (snap : ClusterSnapshot) : AffinityValid snap [] := by
  intro ak t h
  simp [lookupMap] at h

theorem compile_sound {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap)
    (rng : Nat) (p : Packet) :
    evalNft (compile snap) rng p = k8sRoute snap rng p := by
  unfold evalNft k8sRoute
  rw [compile_sound_stateful hwf (empty_affinity_valid snap) rng p]

/-! ### Theorem 6: Inductive Preservation of `AffinityValid` Across Packet Evaluation -/

theorem upsertMap_preserves_affinityValid {snap : ClusterSnapshot} {aff : AffinityCache}
    (hinv : AffinityValid snap aff) {ak : AffinityKey} {t : Target}
    {svc : ServiceSpec}
    (hfind : snap.services.find? (fun s => s.key == ak.key) = some svc)
    (haff_on : (affinityTimeoutOf svc).isSome = true)
    (hmem : t ∈ (selectEndpoints svc (isExternalSrc snap.podCidrs ak.srcIp)).map toTarget) :
    AffinityValid snap (upsertMap aff ak t) := by
  intro ak' t' hlk
  by_cases h : ak = ak'
  · subst h
    rw [lookupMap_upsert_self] at hlk
    have ht : t = t' := Option.some.inj hlk
    subst ht
    exact ⟨svc, hfind, haff_on, hmem⟩
  · rw [lookupMap_upsert_ne aff t h] at hlk
    exact hinv ak' t' hlk

theorem evalNftStateful_preserves_affinityValid {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap)
    {aff : AffinityCache} (hinv : AffinityValid snap aff) (rng : Nat) (p : Packet) :
    AffinityValid snap (evalNftStateful (compile snap) aff rng p).2 := by
  rw [compile_sound_stateful hwf hinv rng p]
  unfold k8sRouteStateful
  dsimp only
  cases hfind : snap.services.find? (fun s => s.key == p.serviceKey) with
  | none =>
    dsimp only
    split
    · exact hinv
    · split <;> exact hinv
  | some svc =>
    dsimp only
    cases hdrop : (isExternalSrc snap.podCidrs p.srcIp && !sourceAllowed svc.sourceRanges p.srcIp)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsel : selectEndpoints svc (isExternalSrc snap.podCidrs p.srcIp) with
      | nil =>
        dsimp only
        cases activePolicy svc (isExternalSrc snap.podCidrs p.srcIp) <;> exact hinv
      | cons ep1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only
          cases haff : affinityTimeoutOf svc with
          | none => exact hinv
          | some timeout =>
            dsimp only
            have hmem : toTarget ep1 ∈ (selectEndpoints svc (isExternalSrc snap.podCidrs p.srcIp)).map toTarget := by
              rw [hsel]; exact List.mem_cons_self
            cases lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
            | none =>
              exact upsertMap_preserves_affinityValid hinv hfind (by simp [haff]) hmem
            | some cached =>
              dsimp only
              cases ([ep1].map toTarget).contains cached
              · exact upsertMap_preserves_affinityValid hinv hfind (by simp [haff]) hmem
              · exact hinv
        | cons ep2 rest2 =>
          dsimp only
          let all := ep1 :: ep2 :: rest2
          have hlt : rng % all.length < all.length := Nat.mod_lt rng (by simp [all])
          have hmem : toTarget (all[rng % all.length]'hlt) ∈ (selectEndpoints svc (isExternalSrc snap.podCidrs p.srcIp)).map toTarget := by
            rw [hsel]
            exact List.mem_map.mpr ⟨all[rng % all.length]'hlt, List.getElem_mem hlt, rfl⟩
          cases haff : affinityTimeoutOf svc with
          | none => exact hinv
          | some timeout =>
            dsimp only
            cases lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
            | none =>
              exact upsertMap_preserves_affinityValid hinv hfind (by simp [haff]) hmem
            | some cached =>
              dsimp only
              cases (all.map toTarget).contains cached
              · exact upsertMap_preserves_affinityValid hinv hfind (by simp [haff]) hmem
              · exact hinv
    · simp only [↓reduceIte]
      exact hinv

/-! ### Theorem 7: `SessionAffinity: ClientIP` Stickiness -/

theorem affinity_stickiness {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap)
    {aff : AffinityCache} (hinv : AffinityValid snap aff)
    {svc : ServiceSpec} (hfind : snap.services.find? (fun s => s.key == p.serviceKey) = some svc)
    (hallowed : !(isExternalSrc snap.podCidrs p.srcIp && !sourceAllowed svc.sourceRanges p.srcIp))
    {timeout : Nat} (haff_on : affinityTimeoutOf svc = some timeout)
    (hne : (selectEndpoints svc (isExternalSrc snap.podCidrs p.srcIp)).isEmpty = false)
    (rng1 rng2 : Nat) :
    let res1 := evalNftStateful (compile snap) aff rng1 p
    let res2 := evalNftStateful (compile snap) res1.2 rng2 p
    res2.1 = res1.1 := by
  have hinv1 : AffinityValid snap (evalNftStateful (compile snap) aff rng1 p).2 :=
    evalNftStateful_preserves_affinityValid hwf hinv rng1 p
  dsimp only
  rw [compile_sound_stateful hwf hinv1 rng2 p, compile_sound_stateful hwf hinv rng1 p]
  unfold k8sRouteStateful
  have hnot_drop : (isExternalSrc snap.podCidrs p.srcIp && !sourceAllowed svc.sourceRanges p.srcIp) = false := by
    cases hb : (isExternalSrc snap.podCidrs p.srcIp && !sourceAllowed svc.sourceRanges p.srcIp)
    · rfl
    · rw [hb] at hallowed; exact Bool.noConfusion hallowed
  simp only [hfind, hnot_drop, Bool.false_eq_true, ↓reduceIte, haff_on]
  cases hsel : selectEndpoints svc (isExternalSrc snap.podCidrs p.srcIp) with
  | nil =>
    rw [hsel] at hne
    exact Bool.noConfusion hne
  | cons ep1 rest1 =>
    cases rest1 with
    | nil =>
      have hmem : ([ep1].map toTarget).contains (toTarget ep1) = true := by simp
      cases hlk : lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
      | none =>
        dsimp only
        simp only [lookupMap_upsert_self, hmem, ↓reduceIte]
      | some cached =>
        dsimp only
        cases hc : ([ep1].map toTarget).contains cached with
        | true =>
          simp only [hlk, hc, ↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lookupMap_upsert_self, hmem]
    | cons ep2 rest2 =>
      let all := ep1 :: ep2 :: rest2
      have hlt1 : rng1 % all.length < all.length := Nat.mod_lt rng1 (by simp [all])
      have hmem1 : (all.map toTarget).contains (toTarget (all[rng1 % all.length]'hlt1)) = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨all[rng1 % all.length]'hlt1, List.getElem_mem hlt1, rfl⟩)
      cases hlk : lookupMap aff { key := p.serviceKey, srcIp := p.srcIp } with
      | none =>
        dsimp only
        simp only [lookupMap_upsert_self, hmem1, ↓reduceIte, all]
      | some cached =>
        dsimp only
        cases hc : (all.map toTarget).contains cached with
        | true =>
          simp only [hlk, hc, ↓reduceIte, all]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lookupMap_upsert_self, hmem1, all]

/-! ### Theorem 8: End-to-End Incremental Reconciliation + Pruning Soundness -/

section DiffProofs

def NoDupTable (t : NftTable) : Prop :=
  NoDupKeys t.firewallRanges ∧
  NoDupKeys t.affinityTimeoutMap ∧
  NoDupKeys t.singleEpMap ∧
  NoDupKeys t.dispatchVmap ∧
  NoDupKeys t.epRingMap

theorem noDupKeys_append {K V : Type} {m1 m2 : List (K × V)}
    (h1 : NoDupKeys m1) (h2 : NoDupKeys m2)
    (hdisj : ∀ p1 ∈ m1, ∀ p2 ∈ m2, p1.1 ≠ p2.1) :
    NoDupKeys (m1 ++ m2) := by
  induction m1 with
  | nil => exact h2
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases h1 with ⟨hfresh, htl⟩
    refine ⟨?_, ih htl (fun p1 hp1 => hdisj p1 (List.mem_cons_of_mem _ hp1))⟩
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact hfresh p hp1
    · exact Ne.symm (hdisj (k, v) List.mem_cons_self p hp2)

theorem buildRingEntries_mem_key {path : PathKey} {eps : List Endpoint} {startSlot : Nat}
    {p : RingKey × Target} (hmem : p ∈ buildRingEntries path eps startSlot) :
    p.1.path = path ∧ startSlot ≤ p.1.slot := by
  induction eps generalizing startSlot with
  | nil => simp [buildRingEntries] at hmem
  | cons ep rest ih =>
    simp only [buildRingEntries, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · subst hhead; exact ⟨rfl, Nat.le_refl _⟩
    · have ⟨hp, hs⟩ := ih htail
      exact ⟨hp, Nat.le_trans (Nat.le_succ _) hs⟩

theorem noDupKeys_buildRingEntries (path : PathKey) (eps : List Endpoint) (startSlot : Nat) :
    NoDupKeys (buildRingEntries path eps startSlot) := by
  induction eps generalizing startSlot with
  | nil => trivial
  | cons ep rest ih =>
    refine ⟨?_, ih (startSlot + 1)⟩
    intro p hp heq
    have ⟨_, hge⟩ := buildRingEntries_mem_key hp
    have hslot : p.1.slot = startSlot := congrArg RingKey.slot heq
    omega

theorem mem_compileFirewall_key {svcs : List ServiceSpec} {p : ServiceKey × List Cidr}
    (h : p ∈ compileFirewall svcs) : ∃ s ∈ svcs, s.key = p.1 := by
  induction svcs with
  | nil => simp [compileFirewall] at h
  | cons s rest ih =>
    simp only [compileFirewall] at h
    by_cases he : s.sourceRanges.isEmpty
    · simp only [he, ↓reduceIte] at h
      rcases ih h with ⟨s', hs', hk⟩
      exact ⟨s', List.mem_cons_of_mem _ hs', hk⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with hhead | htail
      · subst hhead; exact ⟨s, List.mem_cons_self, rfl⟩
      · rcases ih htail with ⟨s', hs', hk⟩
        exact ⟨s', List.mem_cons_of_mem _ hs', hk⟩

theorem noDupKeys_compileFirewall {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) :
    NoDupKeys (compileFirewall svcs) := by
  induction svcs with
  | nil => trivial
  | cons s rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileFirewall]
    by_cases he : s.sourceRanges.isEmpty
    · simp [he, ih huniq_rest]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ih huniq_rest⟩
      intro p hp
      rcases mem_compileFirewall_key hp with ⟨s', hs', hk⟩
      rw [← hk]
      exact hfresh s' hs'

theorem mem_compileAffinityPath {svc : ServiceSpec} {b : Bool} {p : PathKey × Nat}
    (h : p ∈ compileAffinityPath svc b) : p.1 = { key := svc.key, isExternal := b } := by
  unfold compileAffinityPath at h
  cases hempty : (selectEndpoints svc b).isEmpty
  · rw [hempty] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases haff : affinityTimeoutOf svc with
    | none => simp [haff] at h
    | some t =>
      simp only [haff, List.mem_singleton] at h
      rw [h]
  · simp [hempty] at h

theorem mem_compileAffinity {svcs : List ServiceSpec} {p : PathKey × Nat}
    (h : p ∈ compileAffinity svcs) : ∃ s ∈ svcs, s.key = p.1.key := by
  induction svcs with
  | nil => simp [compileAffinity] at h
  | cons s rest ih =>
    simp only [compileAffinity, List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · have hk := mem_compileAffinityPath h1; exact ⟨s, List.mem_cons_self, by rw [hk]⟩
    · have hk := mem_compileAffinityPath h2; exact ⟨s, List.mem_cons_self, by rw [hk]⟩
    · rcases ih h3 with ⟨s', hs', hk⟩; exact ⟨s', List.mem_cons_of_mem _ hs', hk⟩

theorem noDupKeys_compileAffinityPath (svc : ServiceSpec) (b : Bool) :
    NoDupKeys (compileAffinityPath svc b) := by
  unfold compileAffinityPath
  cases hempty : (selectEndpoints svc b).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases affinityTimeoutOf svc with
    | none => trivial
    | some _ => exact ⟨fun _ hp => False.elim (List.not_mem_nil hp), trivial⟩
  · simp [NoDupKeys]

theorem noDupKeys_compileAffinity {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) :
    NoDupKeys (compileAffinity svcs) := by
  induction svcs with
  | nil => trivial
  | cons s rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileAffinity]
    apply noDupKeys_append
    · apply noDupKeys_append (noDupKeys_compileAffinityPath s false) (noDupKeys_compileAffinityPath s true)
      intro p1 h1 p2 h2 heq
      have hk1 := mem_compileAffinityPath h1
      have hk2 := mem_compileAffinityPath h2
      rw [hk1, hk2] at heq
      exact Bool.noConfusion (congrArg PathKey.isExternal heq)
    · exact ih huniq_rest
    · intro p1 h1 p2 h2 heq
      simp only [List.mem_append] at h1
      have hk1 : p1.1.key = s.key := by
        rcases h1 with h1a | h1b
        · rw [mem_compileAffinityPath h1a]
        · rw [mem_compileAffinityPath h1b]
      rcases mem_compileAffinity h2 with ⟨s', hs', hk2⟩
      exact hfresh s' hs' (by rw [hk2, ← heq, hk1])

theorem mem_compileSinglePath {svc : ServiceSpec} {b : Bool} {p : PathKey × Target}
    (h : p ∈ compileSinglePath svc b) : p.1 = { key := svc.key, isExternal := b } := by
  unfold compileSinglePath at h
  cases hsel : selectEndpoints svc b with
  | nil => simp [hsel] at h
  | cons ep rest =>
    cases rest with
    | nil =>
      simp only [hsel, List.mem_singleton] at h
      rw [h]
    | cons _ _ => simp [hsel] at h

theorem mem_compileSingleEp {svcs : List ServiceSpec} {p : PathKey × Target}
    (h : p ∈ compileSingleEp svcs) : ∃ s ∈ svcs, s.key = p.1.key := by
  induction svcs with
  | nil => simp [compileSingleEp] at h
  | cons s rest ih =>
    simp only [compileSingleEp, List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · have hk := mem_compileSinglePath h1; exact ⟨s, List.mem_cons_self, by rw [hk]⟩
    · have hk := mem_compileSinglePath h2; exact ⟨s, List.mem_cons_self, by rw [hk]⟩
    · rcases ih h3 with ⟨s', hs', hk⟩; exact ⟨s', List.mem_cons_of_mem _ hs', hk⟩

theorem noDupKeys_compileSinglePath (svc : ServiceSpec) (b : Bool) :
    NoDupKeys (compileSinglePath svc b) := by
  unfold compileSinglePath
  cases selectEndpoints svc b with
  | nil => trivial
  | cons ep rest =>
    cases rest with
    | nil => exact ⟨fun _ hp => False.elim (List.not_mem_nil hp), trivial⟩
    | cons _ _ => trivial

theorem noDupKeys_compileSingleEp {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) :
    NoDupKeys (compileSingleEp svcs) := by
  induction svcs with
  | nil => trivial
  | cons s rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileSingleEp]
    apply noDupKeys_append
    · apply noDupKeys_append (noDupKeys_compileSinglePath s false) (noDupKeys_compileSinglePath s true)
      intro p1 h1 p2 h2 heq
      have hk1 := mem_compileSinglePath h1
      have hk2 := mem_compileSinglePath h2
      rw [hk1, hk2] at heq
      exact Bool.noConfusion (congrArg PathKey.isExternal heq)
    · exact ih huniq_rest
    · intro p1 h1 p2 h2 heq
      simp only [List.mem_append] at h1
      have hk1 : p1.1.key = s.key := by
        rcases h1 with h1a | h1b
        · rw [mem_compileSinglePath h1a]
        · rw [mem_compileSinglePath h1b]
      rcases mem_compileSingleEp h2 with ⟨s', hs', hk2⟩
      exact hfresh s' hs' (by rw [hk2, ← heq, hk1])

theorem mem_compileDispatchPath {svc : ServiceSpec} {b : Bool} {p : PathKey × Nat}
    (h : p ∈ compileDispatchPath svc b) : p.1 = { key := svc.key, isExternal := b } := by
  unfold compileDispatchPath at h
  cases hsel : selectEndpoints svc b with
  | nil => simp [hsel] at h
  | cons ep1 rest1 =>
    cases rest1 with
    | nil => simp [hsel] at h
    | cons ep2 rest2 =>
      simp only [hsel, List.mem_singleton] at h
      rw [h]

theorem mem_compileDispatch {svcs : List ServiceSpec} {p : PathKey × Nat}
    (h : p ∈ compileDispatch svcs) : ∃ s ∈ svcs, s.key = p.1.key := by
  induction svcs with
  | nil => simp [compileDispatch] at h
  | cons s rest ih =>
    simp only [compileDispatch, List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · have hk := mem_compileDispatchPath h1; exact ⟨s, List.mem_cons_self, by rw [hk]⟩
    · have hk := mem_compileDispatchPath h2; exact ⟨s, List.mem_cons_self, by rw [hk]⟩
    · rcases ih h3 with ⟨s', hs', hk⟩; exact ⟨s', List.mem_cons_of_mem _ hs', hk⟩

theorem noDupKeys_compileDispatchPath (svc : ServiceSpec) (b : Bool) :
    NoDupKeys (compileDispatchPath svc b) := by
  unfold compileDispatchPath
  cases selectEndpoints svc b with
  | nil => trivial
  | cons ep1 rest1 =>
    cases rest1 with
    | nil => trivial
    | cons ep2 rest2 => exact ⟨fun _ hp => False.elim (List.not_mem_nil hp), trivial⟩

theorem noDupKeys_compileDispatch {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) :
    NoDupKeys (compileDispatch svcs) := by
  induction svcs with
  | nil => trivial
  | cons s rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileDispatch]
    apply noDupKeys_append
    · apply noDupKeys_append (noDupKeys_compileDispatchPath s false) (noDupKeys_compileDispatchPath s true)
      intro p1 h1 p2 h2 heq
      have hk1 := mem_compileDispatchPath h1
      have hk2 := mem_compileDispatchPath h2
      rw [hk1, hk2] at heq
      exact Bool.noConfusion (congrArg PathKey.isExternal heq)
    · exact ih huniq_rest
    · intro p1 h1 p2 h2 heq
      simp only [List.mem_append] at h1
      have hk1 : p1.1.key = s.key := by
        rcases h1 with h1a | h1b
        · rw [mem_compileDispatchPath h1a]
        · rw [mem_compileDispatchPath h1b]
      rcases mem_compileDispatch h2 with ⟨s', hs', hk2⟩
      exact hfresh s' hs' (by rw [hk2, ← heq, hk1])

theorem mem_compileRingPath {svc : ServiceSpec} {b : Bool} {p : RingKey × Target}
    (h : p ∈ compileRingPath svc b) : p.1.path = { key := svc.key, isExternal := b } := by
  unfold compileRingPath at h
  cases hsel : selectEndpoints svc b with
  | nil => simp [hsel] at h
  | cons ep1 rest1 =>
    cases rest1 with
    | nil => simp [hsel] at h
    | cons ep2 rest2 =>
      simp only [hsel] at h
      exact (buildRingEntries_mem_key h).1

theorem mem_compileRing {svcs : List ServiceSpec} {p : RingKey × Target}
    (h : p ∈ compileRing svcs) : ∃ s ∈ svcs, s.key = p.1.path.key := by
  induction svcs with
  | nil => simp [compileRing] at h
  | cons s rest ih =>
    simp only [compileRing, List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · have hk := mem_compileRingPath h1; exact ⟨s, List.mem_cons_self, by rw [hk]⟩
    · have hk := mem_compileRingPath h2; exact ⟨s, List.mem_cons_self, by rw [hk]⟩
    · rcases ih h3 with ⟨s', hs', hk⟩; exact ⟨s', List.mem_cons_of_mem _ hs', hk⟩

theorem noDupKeys_compileRingPath (svc : ServiceSpec) (b : Bool) :
    NoDupKeys (compileRingPath svc b) := by
  unfold compileRingPath
  cases selectEndpoints svc b with
  | nil => trivial
  | cons ep1 rest1 =>
    cases rest1 with
    | nil => trivial
    | cons ep2 rest2 => exact noDupKeys_buildRingEntries _ _ 0

theorem noDupKeys_compileRing {svcs : List ServiceSpec} (huniq : UniqueServiceKeys svcs) :
    NoDupKeys (compileRing svcs) := by
  induction svcs with
  | nil => trivial
  | cons s rest ih =>
    rcases huniq with ⟨hfresh, huniq_rest⟩
    simp only [compileRing]
    apply noDupKeys_append
    · apply noDupKeys_append (noDupKeys_compileRingPath s false) (noDupKeys_compileRingPath s true)
      intro p1 h1 p2 h2 heq
      have hk1 := mem_compileRingPath h1
      have hk2 := mem_compileRingPath h2
      have hp : p1.1.path = p2.1.path := congrArg RingKey.path heq
      rw [hk1, hk2] at hp
      exact Bool.noConfusion (congrArg PathKey.isExternal hp)
    · exact ih huniq_rest
    · intro p1 h1 p2 h2 heq
      simp only [List.mem_append] at h1
      have hk1 : p1.1.path.key = s.key := by
        rcases h1 with h1a | h1b
        · rw [mem_compileRingPath h1a]
        · rw [mem_compileRingPath h1b]
      rcases mem_compileRing h2 with ⟨s', hs', hk2⟩
      have hp : p1.1.path.key = p2.1.path.key := congrArg (fun r => r.path.key) heq
      exact hfresh s' hs' (by rw [hk2, ← hp, hk1])

theorem compile_noDupTable {snap : ClusterSnapshot} (hwf : WellFormedSnapshot snap) :
    NoDupTable (compile snap) :=
  ⟨noDupKeys_compileFirewall hwf,
   noDupKeys_compileAffinity hwf,
   noDupKeys_compileSingleEp hwf,
   noDupKeys_compileDispatch hwf,
   noDupKeys_compileRing hwf⟩

/-! #### Field-level orthogonality for `applyBatch` -/

theorem applyBatch_append (t : NftTable) (b1 b2 : NetlinkBatch) :
    applyBatch t (b1 ++ b2) = applyBatch (applyBatch t b1) b2 := by
  simp [applyBatch, List.foldl_append]

theorem applyBatch_map_unchanged {α : Type} (proj : NftTable → α)
    (t : NftTable) (ops : NetlinkBatch)
    (h : ∀ tbl op, op ∈ ops → proj (applyOp tbl op) = proj tbl) :
    proj (applyBatch t ops) = proj t := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    simp only [applyBatch, List.foldl_cons]
    have h1 := ih (applyOp t op) (fun tbl o ho => h tbl o (List.mem_cons_of_mem _ ho))
    have h2 := h t op List.mem_cons_self
    exact h1.trans h2

theorem foldl_map_del {K V : Type} [BEq K]
    (proj : NftTable → List (K × V))
    (mkDel : K → NetlinkOp)
    (hdel : ∀ tbl k, proj (applyOp tbl (mkDel k)) = removeMap (proj tbl) k)
    (t : NftTable) (ks : List K) :
    proj (applyBatch t (ks.map mkDel)) = ks.foldl removeMap (proj t) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, applyBatch, List.foldl_cons]
    exact (ih (applyOp t (mkDel k))).trans (by rw [hdel])

theorem foldl_map_add {K V : Type} [BEq K]
    (proj : NftTable → List (K × V))
    (mkAdd : K → V → NetlinkOp)
    (hadd : ∀ tbl k v, proj (applyOp tbl (mkAdd k v)) = upsertMap (proj tbl) k v)
    (t : NftTable) (es : List (K × V)) :
    proj (applyBatch t (es.map (fun p => mkAdd p.1 p.2))) =
      es.foldl (fun acc p => upsertMap acc p.1 p.2) (proj t) := by
  induction es generalizing t with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, applyBatch, List.foldl_cons]
    exact (ih (applyOp t (mkAdd k v))).trans (by rw [hadd])

theorem foldl_set_del {K : Type} [BEq K]
    (proj : NftTable → List K)
    (mkDel : K → NetlinkOp)
    (hdel : ∀ tbl k, proj (applyOp tbl (mkDel k)) = removeSet (proj tbl) k)
    (t : NftTable) (ks : List K) :
    proj (applyBatch t (ks.map mkDel)) = ks.foldl removeSet (proj t) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, applyBatch, List.foldl_cons]
    exact (ih (applyOp t (mkDel k))).trans (by rw [hdel])

theorem foldl_set_add {K : Type} [BEq K]
    (proj : NftTable → List K)
    (mkAdd : K → NetlinkOp)
    (hadd : ∀ tbl k, proj (applyOp tbl (mkAdd k)) = insertSet (proj tbl) k)
    (t : NftTable) (ks : List K) :
    proj (applyBatch t (ks.map mkAdd)) = ks.foldl insertSet (proj t) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, applyBatch, List.foldl_cons]
    exact (ih (applyOp t (mkAdd k))).trans (by rw [hadd])

theorem applyBatch_diffMap_lookup {K V : Type} [BEq K] [LawfulBEq K] [BEq V] [LawfulBEq V]
    (proj : NftTable → List (K × V))
    (mkDel : K → NetlinkOp) (mkAdd : K → V → NetlinkOp)
    (hdel : ∀ tbl k, proj (applyOp tbl (mkDel k)) = removeMap (proj tbl) k)
    (hadd : ∀ tbl k v, proj (applyOp tbl (mkAdd k v)) = upsertMap (proj tbl) k v)
    (t : NftTable) (newMap : List (K × V)) (hnd : NoDupKeys newMap) (k : K) :
    lookupMap (proj (applyBatch t (diffMapOps mkDel mkAdd (proj t) newMap))) k =
      lookupMap newMap k := by
  unfold diffMapOps
  rw [applyBatch_append]
  have hmap_del :
      ((proj t).filter (fun p => (lookupMap newMap p.1).isNone)).map (fun p => mkDel p.1) =
      (((proj t).filter (fun p => (lookupMap newMap p.1).isNone)).map Prod.fst).map mkDel := by
    simp [List.map_map, Function.comp_def]
  rw [hmap_del]
  rw [foldl_map_add proj mkAdd hadd]
  rw [foldl_map_del proj mkDel hdel]
  exact applyDiffMap_lookup (proj t) newMap hnd k

theorem applyBatch_diffSet_contains {K : Type} [BEq K] [LawfulBEq K]
    (proj : NftTable → List K)
    (mkDel : K → NetlinkOp) (mkAdd : K → NetlinkOp)
    (hdel : ∀ tbl k, proj (applyOp tbl (mkDel k)) = removeSet (proj tbl) k)
    (hadd : ∀ tbl k, proj (applyOp tbl (mkAdd k)) = insertSet (proj tbl) k)
    (t : NftTable) (newSet : List K) (y : K) :
    (proj (applyBatch t (diffSetOps mkDel mkAdd (proj t) newSet))).contains y =
      newSet.contains y := by
  unfold diffSetOps
  rw [applyBatch_append]
  rw [foldl_set_add proj mkAdd hadd]
  rw [foldl_set_del proj mkDel hdel]
  exact applyDiffSet_contains (proj t) newSet y

theorem mem_diffMapOps {K V : Type} [BEq K] [BEq V]
    {mkDel : K → NetlinkOp} {mkAdd : K → V → NetlinkOp}
    {m1 m2 : List (K × V)} {op : NetlinkOp}
    (h : op ∈ diffMapOps mkDel mkAdd m1 m2) :
    (∃ k, op = mkDel k) ∨ (∃ k v, op = mkAdd k v) := by
  unfold diffMapOps at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
  · exact Or.inl ⟨p.1, rfl⟩
  · exact Or.inr ⟨p.1, p.2, rfl⟩

theorem mem_diffSetOps {K : Type} [BEq K]
    {mkDel : K → NetlinkOp} {mkAdd : K → NetlinkOp}
    {s1 s2 : List K} {op : NetlinkOp}
    (h : op ∈ diffSetOps mkDel mkAdd s1 s2) :
    (∃ k, op = mkDel k) ∨ (∃ k, op = mkAdd k) := by
  unfold diffSetOps at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

theorem applyBatch_planDiff_equiv (t1 t2 : NftTable) (hnd : NoDupTable t2) :
    TableEquiv (applyBatch t1 (planDiff t1 t2)) t2 := by
  rcases hnd with ⟨hnd_fw, hnd_af, hnd_se, hnd_disp, hnd_ring⟩
  unfold planDiff
  let b1 := diffMapOps NetlinkOp.delFirewall NetlinkOp.addFirewall t1.firewallRanges t2.firewallRanges
  let b2 := diffMapOps NetlinkOp.delAffinityTimeout NetlinkOp.addAffinityTimeout t1.affinityTimeoutMap t2.affinityTimeoutMap
  let b3 := diffMapOps NetlinkOp.delSingleEp NetlinkOp.addSingleEp t1.singleEpMap t2.singleEpMap
  let b4 := diffMapOps NetlinkOp.delDispatch NetlinkOp.addDispatch t1.dispatchVmap t2.dispatchVmap
  let b5 := diffMapOps NetlinkOp.delRingElem NetlinkOp.addRingElem t1.epRingMap t2.epRingMap
  let b6 := diffSetOps NetlinkOp.delNoEpDrop NetlinkOp.addNoEpDrop t1.noEpDropSet t2.noEpDropSet
  let b7 := diffSetOps NetlinkOp.delNoEpReject NetlinkOp.addNoEpReject t1.noEpRejectSet t2.noEpRejectSet
  let b8 := diffSetOps NetlinkOp.delClusterIp NetlinkOp.addClusterIp t1.clusterIpsSet t2.clusterIpsSet
  let b9 := diffSetOps NetlinkOp.delServiceCidr NetlinkOp.addServiceCidr t1.serviceCidrsSet t2.serviceCidrsSet
  let b10 := diffSetOps NetlinkOp.delPodCidr NetlinkOp.addPodCidr t1.podCidrsSet t2.podCidrsSet
  let b11 := diffSetOps NetlinkOp.delLbChain NetlinkOp.addLbChain t1.lbChains t2.lbChains
  let s1 := applyBatch t1 b1
  let s2 := applyBatch s1 b2
  let s3 := applyBatch s2 b3
  let s4 := applyBatch s3 b4
  let s5 := applyBatch s4 b5
  let s6 := applyBatch s5 b6
  let s7 := applyBatch s6 b7
  let s8 := applyBatch s7 b8
  let s9 := applyBatch s8 b9
  let s10 := applyBatch s9 b10
  let s11 := applyBatch s10 b11
  have hall : applyBatch t1 (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11) = s11 := by
    simp only [applyBatch_append, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  change TableEquiv (applyBatch t1 (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11)) t2
  rw [hall]
  have h_fw : s11.firewallRanges = s1.firewallRanges := by
    have h10 : s11.firewallRanges = s10.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.firewallRanges = s9.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.firewallRanges = s8.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.firewallRanges = s7.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.firewallRanges = s6.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.firewallRanges = s5.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.firewallRanges = s4.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.firewallRanges = s3.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.firewallRanges = s2.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.firewallRanges = s1.firewallRanges := applyBatch_map_unchanged NftTable.firewallRanges s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have h_af_pre : s1.affinityTimeoutMap = t1.affinityTimeoutMap :=
    applyBatch_map_unchanged NftTable.affinityTimeoutMap t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
  have h_af_post : s11.affinityTimeoutMap = s2.affinityTimeoutMap := by
    have h10 : s11.affinityTimeoutMap = s10.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.affinityTimeoutMap = s9.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.affinityTimeoutMap = s8.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.affinityTimeoutMap = s7.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.affinityTimeoutMap = s6.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.affinityTimeoutMap = s5.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.affinityTimeoutMap = s4.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.affinityTimeoutMap = s3.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.affinityTimeoutMap = s2.affinityTimeoutMap := applyBatch_map_unchanged NftTable.affinityTimeoutMap s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
  have h_se_pre : s2.singleEpMap = t1.singleEpMap := by
    have h1 : s2.singleEpMap = s1.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.singleEpMap = t1.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h1, h0]
  have h_se_post : s11.singleEpMap = s3.singleEpMap := by
    have h10 : s11.singleEpMap = s10.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.singleEpMap = s9.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.singleEpMap = s8.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.singleEpMap = s7.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.singleEpMap = s6.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.singleEpMap = s5.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.singleEpMap = s4.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.singleEpMap = s3.singleEpMap := applyBatch_map_unchanged NftTable.singleEpMap s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h10, h9, h8, h7, h6, h5, h4, h3]
  have h_dp_pre : s3.dispatchVmap = t1.dispatchVmap := by
    have h2 : s3.dispatchVmap = s2.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.dispatchVmap = s1.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.dispatchVmap = t1.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h2, h1, h0]
  have h_dp_post : s11.dispatchVmap = s4.dispatchVmap := by
    have h10 : s11.dispatchVmap = s10.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.dispatchVmap = s9.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.dispatchVmap = s8.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.dispatchVmap = s7.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.dispatchVmap = s6.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.dispatchVmap = s5.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.dispatchVmap = s4.dispatchVmap := applyBatch_map_unchanged NftTable.dispatchVmap s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h10, h9, h8, h7, h6, h5, h4]
  have h_rg_pre : s4.epRingMap = t1.epRingMap := by
    have h3 : s4.epRingMap = s3.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.epRingMap = s2.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.epRingMap = s1.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.epRingMap = t1.epRingMap := applyBatch_map_unchanged NftTable.epRingMap t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h3, h2, h1, h0]
  have h_rg_post : s11.epRingMap = s5.epRingMap := by
    have h10 : s11.epRingMap = s10.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.epRingMap = s9.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.epRingMap = s8.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.epRingMap = s7.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.epRingMap = s6.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.epRingMap = s5.epRingMap := applyBatch_map_unchanged NftTable.epRingMap s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    rw [h10, h9, h8, h7, h6, h5]
  have h_nd_pre : s5.noEpDropSet = t1.noEpDropSet := by
    have h4 : s5.noEpDropSet = s4.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.noEpDropSet = s3.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.noEpDropSet = s2.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.noEpDropSet = s1.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.noEpDropSet = t1.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h4, h3, h2, h1, h0]
  have h_nd_post : s11.noEpDropSet = s6.noEpDropSet := by
    have h10 : s11.noEpDropSet = s10.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.noEpDropSet = s9.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.noEpDropSet = s8.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.noEpDropSet = s7.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.noEpDropSet = s6.noEpDropSet := applyBatch_map_unchanged NftTable.noEpDropSet s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    rw [h10, h9, h8, h7, h6]
  have h_nr_pre : s6.noEpRejectSet = t1.noEpRejectSet := by
    have h5 : s6.noEpRejectSet = s5.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.noEpRejectSet = s4.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.noEpRejectSet = s3.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.noEpRejectSet = s2.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.noEpRejectSet = s1.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.noEpRejectSet = t1.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h5, h4, h3, h2, h1, h0]
  have h_nr_post : s11.noEpRejectSet = s7.noEpRejectSet := by
    have h10 : s11.noEpRejectSet = s10.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.noEpRejectSet = s9.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.noEpRejectSet = s8.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.noEpRejectSet = s7.noEpRejectSet := applyBatch_map_unchanged NftTable.noEpRejectSet s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    rw [h10, h9, h8, h7]
  have h_ci_pre : s7.clusterIpsSet = t1.clusterIpsSet := by
    have h6 : s7.clusterIpsSet = s6.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.clusterIpsSet = s5.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.clusterIpsSet = s4.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.clusterIpsSet = s3.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.clusterIpsSet = s2.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.clusterIpsSet = s1.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.clusterIpsSet = t1.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h6, h5, h4, h3, h2, h1, h0]
  have h_ci_post : s11.clusterIpsSet = s8.clusterIpsSet := by
    have h10 : s11.clusterIpsSet = s10.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.clusterIpsSet = s9.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.clusterIpsSet = s8.clusterIpsSet := applyBatch_map_unchanged NftTable.clusterIpsSet s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    rw [h10, h9, h8]
  have h_sc_pre : s8.serviceCidrsSet = t1.serviceCidrsSet := by
    have h7 : s8.serviceCidrsSet = s7.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.serviceCidrsSet = s6.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.serviceCidrsSet = s5.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.serviceCidrsSet = s4.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.serviceCidrsSet = s3.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.serviceCidrsSet = s2.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.serviceCidrsSet = s1.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.serviceCidrsSet = t1.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h7, h6, h5, h4, h3, h2, h1, h0]
  have h_sc_post : s11.serviceCidrsSet = s9.serviceCidrsSet := by
    have h10 : s11.serviceCidrsSet = s10.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h9 : s10.serviceCidrsSet = s9.serviceCidrsSet := applyBatch_map_unchanged NftTable.serviceCidrsSet s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    rw [h10, h9]
  have h_pc_pre : s9.podCidrsSet = t1.podCidrsSet := by
    have h8 : s9.podCidrsSet = s8.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.podCidrsSet = s7.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.podCidrsSet = s6.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.podCidrsSet = s5.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.podCidrsSet = s4.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.podCidrsSet = s3.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.podCidrsSet = s2.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.podCidrsSet = s1.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.podCidrsSet = t1.podCidrsSet := applyBatch_map_unchanged NftTable.podCidrsSet t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h8, h7, h6, h5, h4, h3, h2, h1, h0]
  have h_pc_post : s11.podCidrsSet = s10.podCidrsSet :=
    applyBatch_map_unchanged NftTable.podCidrsSet s10 b11 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  have h_lb_pre : s10.lbChains = t1.lbChains := by
    have h9 : s10.lbChains = s9.lbChains := applyBatch_map_unchanged NftTable.lbChains s9 b10 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h8 : s9.lbChains = s8.lbChains := applyBatch_map_unchanged NftTable.lbChains s8 b9 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h7 : s8.lbChains = s7.lbChains := applyBatch_map_unchanged NftTable.lbChains s7 b8 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h6 : s7.lbChains = s6.lbChains := applyBatch_map_unchanged NftTable.lbChains s6 b7 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h5 : s6.lbChains = s5.lbChains := applyBatch_map_unchanged NftTable.lbChains s5 b6 (fun _ _ ho => by rcases mem_diffSetOps ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have h4 : s5.lbChains = s4.lbChains := applyBatch_map_unchanged NftTable.lbChains s4 b5 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h3 : s4.lbChains = s3.lbChains := applyBatch_map_unchanged NftTable.lbChains s3 b4 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h2 : s3.lbChains = s2.lbChains := applyBatch_map_unchanged NftTable.lbChains s2 b3 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h1 : s2.lbChains = s1.lbChains := applyBatch_map_unchanged NftTable.lbChains s1 b2 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    have h0 : s1.lbChains = t1.lbChains := applyBatch_map_unchanged NftTable.lbChains t1 b1 (fun _ _ ho => by rcases mem_diffMapOps ho with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [h_fw]; exact applyBatch_diffMap_lookup NftTable.firewallRanges NetlinkOp.delFirewall NetlinkOp.addFirewall (fun _ _ => rfl) (fun _ _ _ => rfl) t1 t2.firewallRanges hnd_fw k
  · intro k; rw [h_af_post]; simp only [s2, b2, ← h_af_pre]; exact applyBatch_diffMap_lookup NftTable.affinityTimeoutMap NetlinkOp.delAffinityTimeout NetlinkOp.addAffinityTimeout (fun _ _ => rfl) (fun _ _ _ => rfl) s1 t2.affinityTimeoutMap hnd_af k
  · intro k; rw [h_se_post]; simp only [s3, b3, ← h_se_pre]; exact applyBatch_diffMap_lookup NftTable.singleEpMap NetlinkOp.delSingleEp NetlinkOp.addSingleEp (fun _ _ => rfl) (fun _ _ _ => rfl) s2 t2.singleEpMap hnd_se k
  · intro k; rw [h_dp_post]; simp only [s4, b4, ← h_dp_pre]; exact applyBatch_diffMap_lookup NftTable.dispatchVmap NetlinkOp.delDispatch NetlinkOp.addDispatch (fun _ _ => rfl) (fun _ _ _ => rfl) s3 t2.dispatchVmap hnd_disp k
  · intro k; rw [h_rg_post]; simp only [s5, b5, ← h_rg_pre]; exact applyBatch_diffMap_lookup NftTable.epRingMap NetlinkOp.delRingElem NetlinkOp.addRingElem (fun _ _ => rfl) (fun _ _ _ => rfl) s4 t2.epRingMap hnd_ring k
  · intro p; rw [h_nd_post]; simp only [s6, b6, ← h_nd_pre]; exact applyBatch_diffSet_contains NftTable.noEpDropSet NetlinkOp.delNoEpDrop NetlinkOp.addNoEpDrop (fun _ _ => rfl) (fun _ _ => rfl) s5 t2.noEpDropSet p
  · intro p; rw [h_nr_post]; simp only [s7, b7, ← h_nr_pre]; exact applyBatch_diffSet_contains NftTable.noEpRejectSet NetlinkOp.delNoEpReject NetlinkOp.addNoEpReject (fun _ _ => rfl) (fun _ _ => rfl) s6 t2.noEpRejectSet p
  · intro ip; rw [h_ci_post]; simp only [s8, b8, ← h_ci_pre]; exact applyBatch_diffSet_contains NftTable.clusterIpsSet NetlinkOp.delClusterIp NetlinkOp.addClusterIp (fun _ _ => rfl) (fun _ _ => rfl) s7 t2.clusterIpsSet ip
  · intro c; rw [h_sc_post]; simp only [s9, b9, ← h_sc_pre]; exact applyBatch_diffSet_contains NftTable.serviceCidrsSet NetlinkOp.delServiceCidr NetlinkOp.addServiceCidr (fun _ _ => rfl) (fun _ _ => rfl) s8 t2.serviceCidrsSet c
  · intro c; rw [h_pc_post]; simp only [s10, b10, ← h_pc_pre]; exact applyBatch_diffSet_contains NftTable.podCidrsSet NetlinkOp.delPodCidr NetlinkOp.addPodCidr (fun _ _ => rfl) (fun _ _ => rfl) s9 t2.podCidrsSet c
  · intro k; simp only [s11, b11, ← h_lb_pre]; exact applyBatch_diffSet_contains NftTable.lbChains NetlinkOp.delLbChain NetlinkOp.addLbChain (fun _ _ => rfl) (fun _ _ => rfl) s10 t2.lbChains k

theorem any_eq_of_contains_eq {α : Type} [BEq α] [LawfulBEq α]
    {s1 s2 : List α} (h : ∀ x, s1.contains x = s2.contains x) (f : α → Bool) :
    s1.any f = s2.any f := by
  have hmem : ∀ x, x ∈ s1 ↔ x ∈ s2 := by
    intro x
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, h x]
  cases h1 : s1.any f
  · cases h2 : s2.any f
    · rfl
    · rcases List.any_eq_true.mp h2 with ⟨x, hx2, hfx⟩
      have hx1 : x ∈ s1 := (hmem x).mpr hx2
      have h1t : s1.any f = true := List.any_eq_true.mpr ⟨x, hx1, hfx⟩
      rw [h1] at h1t; exact Bool.noConfusion h1t
  · rcases List.any_eq_true.mp h1 with ⟨x, hx1, hfx⟩
    have hx2 : x ∈ s2 := (hmem x).mp hx1
    exact (List.any_eq_true.mpr ⟨x, hx2, hfx⟩).symm

theorem isExternalSrc_of_contains_eq {s1 s2 : List Cidr}
    (h : ∀ c, s1.contains c = s2.contains c) (ip : IpAddr) :
    isExternalSrc s1 ip = isExternalSrc s2 ip := by
  unfold isExternalSrc
  rw [any_eq_of_contains_eq h]

theorem targetValidInTable_of_tableEquiv {t1 t2 : NftTable} (heq : TableEquiv t1 t2)
    (pk : PathKey) (t : Target) :
    targetValidInTable t1 pk t = targetValidInTable t2 pk t := by
  rcases heq with ⟨_, _, hse, hdp, hrg, _, _, _, _, _, _⟩
  unfold targetValidInTable ringContainsTarget
  simp only [hse, hdp, hrg]

theorem pruneAffinity_of_tableEquiv {t1 t2 : NftTable} (heq : TableEquiv t1 t2)
    (aff : AffinityCache) :
    pruneAffinity t1 aff = pruneAffinity t2 aff := by
  have hvalid := targetValidInTable_of_tableEquiv heq
  rcases heq with ⟨_, haf, _, _, _, _, _, _, _, hpc, _⟩
  have hext := isExternalSrc_of_contains_eq hpc
  unfold pruneAffinity
  induction aff with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, hext, haf, hvalid]

theorem evalNftStateful_of_tableEquiv {t1 t2 : NftTable} (heq : TableEquiv t1 t2)
    (aff : AffinityCache) (rng : Nat) (p : Packet) :
    evalNftStateful t1 aff rng p = evalNftStateful t2 aff rng p := by
  rcases heq with ⟨hfw, haf, hse, hdp, hrg, hnd, hnr, hci, hsc, hpc, hlb⟩
  have hext := isExternalSrc_of_contains_eq hpc
  unfold evalNftStateful
  simp only [hext, hfw, haf, hse, hdp, hrg, hnd, hnr, hci, any_eq_of_contains_eq hsc, hlb]

/-- End-to-end incremental reconciliation + control-plane affinity pruning theorem:
    for ANY arbitrary/stale `aff`, applying the minimal netlink diff from `compile s1`
    to `compile s2` and pruning `@affinity` yields a blind O(1) `nf_tables` dataplane
    observationally identical to `k8sRouteStateful s2` on every packet. -/
theorem reconcile_step_sound
    {s1 s2 : ClusterSnapshot} (hwf2 : WellFormedSnapshot s2)
    (aff : AffinityCache) (rng : Nat) (p : Packet) :
    let tDiff := applyBatch (compile s1) (planDiff (compile s1) (compile s2))
    let aff' := pruneAffinity tDiff aff
    evalNftStateful tDiff aff' rng p = k8sRouteStateful s2 aff' rng p := by
  dsimp only
  have heq : TableEquiv (applyBatch (compile s1) (planDiff (compile s1) (compile s2))) (compile s2) :=
    applyBatch_planDiff_equiv (compile s1) (compile s2) (compile_noDupTable hwf2)
  rw [pruneAffinity_of_tableEquiv heq aff]
  rw [evalNftStateful_of_tableEquiv heq]
  exact compile_sound_stateful hwf2 (pruneAffinity_establishes_valid hwf2 aff) rng p

end DiffProofs

end XProxy
