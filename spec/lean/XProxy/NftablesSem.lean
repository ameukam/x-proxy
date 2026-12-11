import XProxy.K8sSpec

namespace XProxy

/-- Netfilter base-chain hook priorities matching KEP-3866. -/
def prioFirewall : Int := -110
def prioDnat : Int := -100
def prioFilter : Int := 0
def prioSrcnat : Int := 100

structure RingKey where
  path : PathKey
  slot : Nat
  deriving DecidableEq, Repr

instance : BEq RingKey where
  beq a b := decide (a = b)

instance : LawfulBEq RingKey where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-! ### Flattened O(1)-Set `nf_tables` Table and Operational Semantics -/

/-- Constant-set (O(1) kernel `nft_set` count) flattened `nf_tables` table.
    - `podCidrsSet`: global `@pod-cidrs` interval set (`LocalTrafficDetector`)
    - `affinityTimeoutMap`: config for the single global `@affinity` dynamic map
      keyed by `(ServiceKey, srcIp)` (`ip saddr . ip daddr . meta l4proto . th dport`). -/
structure NftTable where
  firewallRanges : List (ServiceKey × List Cidr)
  affinityTimeoutMap : List (PathKey × Nat)
  singleEpMap : List (PathKey × Target)
  dispatchVmap : List (PathKey × Nat)
  epRingMap : List (RingKey × Target)
  noEpDropSet : List PathKey
  noEpRejectSet : List PathKey
  clusterIpsSet : List IpAddr
  serviceCidrsSet : List Cidr
  podCidrsSet : List Cidr
  lbChains : List Nat
  deriving DecidableEq, Repr

def NftTable.empty : NftTable :=
  { firewallRanges := []
    affinityTimeoutMap := []
    singleEpMap := []
    dispatchVmap := []
    epRingMap := []
    noEpDropSet := []
    noEpRejectSet := []
    clusterIpsSet := []
    serviceCidrsSet := []
    podCidrsSet := []
    lbChains := [] }

def ringContainsTarget (ring : List (RingKey × Target)) (pk : PathKey) (k : Nat) (t : Target) : Bool :=
  (List.range k).any (fun s => lookupMap ring { path := pk, slot := s } == some t)

/-- Control-plane helper: checks whether `t` is an active backend of `pk` in `tbl`.
    Used ONLY by userspace `pruneAffinity` during reconciliation, never in the kernel dataplane. -/
def targetValidInTable (tbl : NftTable) (pk : PathKey) (t : Target) : Bool :=
  match lookupMap tbl.singleEpMap pk with
  | some t' => t' == t
  | none =>
    match lookupMap tbl.dispatchVmap pk with
    | some k => ringContainsTarget tbl.epRingMap pk k t
    | none => false

/-- Userspace control-plane cleanup run atomically with every reconciliation batch:
    removes stale or disabled entries from `@affinity` so the dataplane can perform
    a blind O(1) lookup with zero secondary membership scans. -/
def pruneAffinity (tbl : NftTable) (aff : AffinityCache) : AffinityCache :=
  aff.filter (fun entry =>
    let pk : PathKey := { key := entry.1.key, isExternal := isExternalSrc tbl.podCidrsSet entry.1.srcIp }
    (lookupMap tbl.affinityTimeoutMap pk).isSome &&
    targetValidInTable tbl pk entry.2)

/-- Faithful `nf_tables` dataplane operational semantics:
    1. Pre-DNAT firewall (`prioFirewall = -110`).
    2. Blind O(1) lookup in global `@affinity` keyed by `(ServiceKey, srcIp)` (NO in-dataplane ring scan!).
    3. Service DNAT via `@single_ep` (`k = 1`) or `@service_dispatch` -> `lb-k` -> `@ep_ring` (`k >= 2`),
       inserting into `@affinity` on miss if enabled (`add @affinity { ... }`).
    4. Filter hooks (`prioFilter = 0`). -/
def evalNftStateful (tbl : NftTable) (aff : AffinityCache) (rng : Nat) (p : Packet) :
    RoutingOutcome × AffinityCache :=
  let sk := p.serviceKey
  let isExt := isExternalSrc tbl.podCidrsSet p.srcIp
  let pk : PathKey := { key := sk, isExternal := isExt }
  let ak : AffinityKey := { key := sk, srcIp := p.srcIp }
  -- 1. Pre-DNAT LoadBalancerSourceRanges filter (prioFirewall = -110)
  let firewallDrop : Bool :=
    if isExt then
      match lookupMap tbl.firewallRanges sk with
      | some ranges => !sourceAllowed ranges p.srcIp
      | none => false
    else
      false
  if firewallDrop then
    (.drop, aff)
  else
    -- 2a. Blind O(1) global @affinity lookup (prioDnat = -100)
    match lookupMap tbl.affinityTimeoutMap pk, lookupMap aff ak with
    | some _, some cached =>
      (.dnat cached.epIp cached.epPort (needsMasq p.srcIp isExt cached.epIp cached.epIsLocal), aff)
    | _, _ =>
      -- 2b. Service DNAT: k=1 fast path or global @ep_ring via lb-k (prioDnat = -100)
      let recordAffinity (t : Target) : AffinityCache :=
        if (lookupMap tbl.affinityTimeoutMap pk).isSome then
          upsertMap aff ak t
        else
          aff
      match lookupMap tbl.singleEpMap pk with
      | some t =>
        (.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), recordAffinity t)
      | none =>
        match lookupMap tbl.dispatchVmap pk with
        | some k =>
          if k > 0 && tbl.lbChains.contains k then
            let slot := rng % k
            match lookupMap tbl.epRingMap { path := pk, slot := slot } with
            | some t =>
              (.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), recordAffinity t)
            | none => (.drop, aff)
          else
            (.drop, aff)
        | none =>
          -- 3. Post-DNAT Filter hooks (prioFilter = 0)
          if tbl.noEpDropSet.contains pk then
            (.drop, aff)
          else if tbl.noEpRejectSet.contains pk then
            (.reject, aff)
          else if tbl.clusterIpsSet.contains p.dstIp then
            (.reject, aff)
          else if tbl.serviceCidrsSet.any (fun c => c.contains p.dstIp) then
            (.drop, aff)
          else
            (.pass, aff)

def evalNft (tbl : NftTable) (rng : Nat) (p : Packet) : RoutingOutcome :=
  (evalNftStateful tbl [] rng p).1

/-! ### Atomic Netlink Batch Operations -/

inductive NetlinkOp where
  | addFirewall (k : ServiceKey) (ranges : List Cidr)
  | delFirewall (k : ServiceKey)
  | addAffinityTimeout (k : PathKey) (timeoutSeconds : Nat)
  | delAffinityTimeout (k : PathKey)
  | addSingleEp (k : PathKey) (t : Target)
  | delSingleEp (k : PathKey)
  | addDispatch (k : PathKey) (card : Nat)
  | delDispatch (k : PathKey)
  | addRingElem (k : RingKey) (t : Target)
  | delRingElem (k : RingKey)
  | addNoEpDrop (p : PathKey)
  | delNoEpDrop (p : PathKey)
  | addNoEpReject (p : PathKey)
  | delNoEpReject (p : PathKey)
  | addClusterIp (ip : IpAddr)
  | delClusterIp (ip : IpAddr)
  | addServiceCidr (c : Cidr)
  | delServiceCidr (c : Cidr)
  | addPodCidr (c : Cidr)
  | delPodCidr (c : Cidr)
  | addLbChain (k : Nat)
  | delLbChain (k : Nat)
  deriving DecidableEq, Repr

abbrev NetlinkBatch := List NetlinkOp

def applyOp (tbl : NftTable) : NetlinkOp → NftTable
  | .addFirewall k r => { tbl with firewallRanges := upsertMap tbl.firewallRanges k r }
  | .delFirewall k => { tbl with firewallRanges := removeMap tbl.firewallRanges k }
  | .addAffinityTimeout k t => { tbl with affinityTimeoutMap := upsertMap tbl.affinityTimeoutMap k t }
  | .delAffinityTimeout k => { tbl with affinityTimeoutMap := removeMap tbl.affinityTimeoutMap k }
  | .addSingleEp k t => { tbl with singleEpMap := upsertMap tbl.singleEpMap k t }
  | .delSingleEp k => { tbl with singleEpMap := removeMap tbl.singleEpMap k }
  | .addDispatch k d => { tbl with dispatchVmap := upsertMap tbl.dispatchVmap k d }
  | .delDispatch k => { tbl with dispatchVmap := removeMap tbl.dispatchVmap k }
  | .addRingElem k t => { tbl with epRingMap := upsertMap tbl.epRingMap k t }
  | .delRingElem k => { tbl with epRingMap := removeMap tbl.epRingMap k }
  | .addNoEpDrop p => { tbl with noEpDropSet := insertSet tbl.noEpDropSet p }
  | .delNoEpDrop p => { tbl with noEpDropSet := removeSet tbl.noEpDropSet p }
  | .addNoEpReject p => { tbl with noEpRejectSet := insertSet tbl.noEpRejectSet p }
  | .delNoEpReject p => { tbl with noEpRejectSet := removeSet tbl.noEpRejectSet p }
  | .addClusterIp ip => { tbl with clusterIpsSet := insertSet tbl.clusterIpsSet ip }
  | .delClusterIp ip => { tbl with clusterIpsSet := removeSet tbl.clusterIpsSet ip }
  | .addServiceCidr c => { tbl with serviceCidrsSet := insertSet tbl.serviceCidrsSet c }
  | .delServiceCidr c => { tbl with serviceCidrsSet := removeSet tbl.serviceCidrsSet c }
  | .addPodCidr c => { tbl with podCidrsSet := insertSet tbl.podCidrsSet c }
  | .delPodCidr c => { tbl with podCidrsSet := removeSet tbl.podCidrsSet c }
  | .addLbChain k => { tbl with lbChains := insertSet tbl.lbChains k }
  | .delLbChain k => { tbl with lbChains := removeSet tbl.lbChains k }

def applyBatch (tbl : NftTable) (ops : NetlinkBatch) : NftTable :=
  ops.foldl applyOp tbl

/-- Extensional equivalence of two `NftTable` instances. -/
def TableEquiv (t1 t2 : NftTable) : Prop :=
  (∀ k, lookupMap t1.firewallRanges k = lookupMap t2.firewallRanges k) ∧
  (∀ k, lookupMap t1.affinityTimeoutMap k = lookupMap t2.affinityTimeoutMap k) ∧
  (∀ k, lookupMap t1.singleEpMap k = lookupMap t2.singleEpMap k) ∧
  (∀ k, lookupMap t1.dispatchVmap k = lookupMap t2.dispatchVmap k) ∧
  (∀ k, lookupMap t1.epRingMap k = lookupMap t2.epRingMap k) ∧
  (∀ p, t1.noEpDropSet.contains p = t2.noEpDropSet.contains p) ∧
  (∀ p, t1.noEpRejectSet.contains p = t2.noEpRejectSet.contains p) ∧
  (∀ ip, t1.clusterIpsSet.contains ip = t2.clusterIpsSet.contains ip) ∧
  (∀ c, t1.serviceCidrsSet.contains c = t2.serviceCidrsSet.contains c) ∧
  (∀ c, t1.podCidrsSet.contains c = t2.podCidrsSet.contains c) ∧
  (∀ k, t1.lbChains.contains k = t2.lbChains.contains k)

end XProxy
