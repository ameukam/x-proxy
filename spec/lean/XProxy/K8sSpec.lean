namespace XProxy

abbrev IpAddr := Nat
abbrev Port := Nat

inductive Proto where
  | tcp
  | udp
  | sctp
  deriving DecidableEq, Repr

instance : BEq Proto where
  beq a b := decide (a = b)

instance : LawfulBEq Proto where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

inductive TrafficPolicy where
  | cluster
  | local
  deriving DecidableEq, Repr

instance : BEq TrafficPolicy where
  beq a b := decide (a = b)

instance : LawfulBEq TrafficPolicy where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

inductive SessionAffinity where
  | none
  | clientIp (timeoutSeconds : Nat)
  deriving DecidableEq, Repr

instance : BEq SessionAffinity where
  beq a b := decide (a = b)

instance : LawfulBEq SessionAffinity where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- Half-open IP address interval `[base, base + size)`. -/
structure Cidr where
  base : IpAddr
  size : Nat
  deriving DecidableEq, Repr

instance : BEq Cidr where
  beq a b := decide (a = b)

instance : LawfulBEq Cidr where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

def Cidr.contains (c : Cidr) (ip : IpAddr) : Bool :=
  decide (c.base ≤ ip ∧ ip - c.base < c.size)

structure ServiceKey where
  vip : IpAddr
  proto : Proto
  port : Port
  deriving DecidableEq, Repr

instance : BEq ServiceKey where
  beq a b := decide (a = b)

instance : LawfulBEq ServiceKey where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

structure PathKey where
  key : ServiceKey
  isExternal : Bool
  deriving DecidableEq, Repr

instance : BEq PathKey where
  beq a b := decide (a = b)

instance : LawfulBEq PathKey where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- Real `nf_tables` global `@affinity` map key: `(ip saddr, ip daddr, l4proto, th dport)`. -/
structure AffinityKey where
  key : ServiceKey
  srcIp : IpAddr
  deriving DecidableEq, Repr

instance : BEq AffinityKey where
  beq a b := decide (a = b)

instance : LawfulBEq AffinityKey where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

structure Endpoint where
  ip : IpAddr
  port : Port
  ready : Bool
  terminating : Bool
  isLocal : Bool
  deriving DecidableEq, Repr

structure Target where
  epIp : IpAddr
  epPort : Port
  epIsLocal : Bool
  deriving DecidableEq, Repr

instance : BEq Target where
  beq a b := decide (a = b)

instance : LawfulBEq Target where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

def toTarget (ep : Endpoint) : Target :=
  { epIp := ep.ip, epPort := ep.port, epIsLocal := ep.isLocal }

structure ServiceSpec where
  key : ServiceKey
  clusterIp : IpAddr
  externalPolicy : TrafficPolicy
  internalPolicy : TrafficPolicy
  sessionAffinity : SessionAffinity
  sourceRanges : List Cidr
  endpoints : List Endpoint
  deriving DecidableEq, Repr

structure ClusterSnapshot where
  services : List ServiceSpec
  serviceCidrs : List Cidr
  /-- Cluster pod CIDRs (`--cluster-cidr` / `LocalTrafficDetector`), determining
      whether a source IP is internal (`in podCidrs`) or external (`not in podCidrs`). -/
  podCidrs : List Cidr
  deriving DecidableEq, Repr

/-- Real IP + L4 packet header (no synthetic `isExternal` flag). -/
structure Packet where
  srcIp : IpAddr
  dstIp : IpAddr
  proto : Proto
  dstPort : Port
  deriving DecidableEq, Repr

def Packet.serviceKey (p : Packet) : ServiceKey :=
  { vip := p.dstIp, proto := p.proto, port := p.dstPort }

inductive RoutingOutcome where
  | dnat (epIp : IpAddr) (epPort : Port) (masq : Bool)
  | drop
  | reject
  | pass
  deriving DecidableEq, Repr

/-! ### Verified Finite Map and Set Primitives -/

def lookupMap {K V : Type} [BEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupMap rest k

def removeMap {K V : Type} [BEq K] (m : List (K × V)) (k : K) : List (K × V) :=
  m.filter (fun p => !(p.1 == k))

def upsertMap {K V : Type} [BEq K] (m : List (K × V)) (k : K) (v : V) : List (K × V) :=
  (k, v) :: removeMap m k

def NoDupKeys {K V : Type} : List (K × V) → Prop
  | [] => True
  | (k, _) :: rest => (∀ p ∈ rest, p.1 ≠ k) ∧ NoDupKeys rest

def removeSet {K : Type} [BEq K] (s : List K) (x : K) : List K :=
  s.filter (fun y => !(y == x))

def insertSet {K : Type} [BEq K] (s : List K) (x : K) : List K :=
  x :: removeSet s x

/-- Global dynamic SessionAffinity cache keyed by `(ServiceKey, srcIp) -> Target`. -/
abbrev AffinityCache := List (AffinityKey × Target)

/-- `LocalTrafficDetector` (`ClusterCIDR` mode): traffic from outside `podCidrs` is external. -/
def isExternalSrc (podCidrs : List Cidr) (srcIp : IpAddr) : Bool :=
  !(podCidrs.any (fun c => c.contains srcIp))

def activePolicy (svc : ServiceSpec) (isExternal : Bool) : TrafficPolicy :=
  if isExternal then svc.externalPolicy else svc.internalPolicy

def affinityTimeoutOf (svc : ServiceSpec) : Option Nat :=
  match svc.sessionAffinity with
  | .none => none
  | .clientIp t => if t > 0 then some t else none

/-- Kubernetes endpoint selection: locality filter, then ready endpoints,
    falling back to terminating endpoints only when zero ready endpoints exist. -/
def selectEndpoints (svc : ServiceSpec) (isExternal : Bool) : List Endpoint :=
  let eligible : List Endpoint :=
    match activePolicy svc isExternal with
    | .local => svc.endpoints.filter Endpoint.isLocal
    | .cluster => svc.endpoints
  let ready := eligible.filter Endpoint.ready
  if ready.isEmpty then
    eligible.filter Endpoint.terminating
  else
    ready

def sourceAllowed (ranges : List Cidr) (srcIp : IpAddr) : Bool :=
  if ranges.isEmpty then
    true
  else
    ranges.any (fun c => c.contains srcIp)

def needsMasq (srcIp : IpAddr) (isExt : Bool) (epIp : IpAddr) (epIsLocal : Bool) : Bool :=
  decide (srcIp = epIp) || (isExt && !epIsLocal)

/-- Control-plane reconciliation invariant on `@affinity`:
    every entry `(ak, t)` present in `aff` belongs to a `ClientIP`-enabled Service
    and points to an active endpoint for `(ak.key, isExternalSrc snap.podCidrs ak.srcIp)`. -/
def AffinityValid (snap : ClusterSnapshot) (aff : AffinityCache) : Prop :=
  ∀ (ak : AffinityKey) (t : Target),
    lookupMap aff ak = some t →
    ∃ svc,
      snap.services.find? (fun s => s.key == ak.key) = some svc ∧
      (affinityTimeoutOf svc).isSome = true ∧
      t ∈ (selectEndpoints svc (isExternalSrc snap.podCidrs ak.srcIp)).map toTarget

/-- Authoritative stateful Kubernetes Service routing specification with `ClientIP` SessionAffinity.
    Precedence:
      1. `LoadBalancerSourceRanges` pre-DNAT drop (external traffic only).
      2. Active `ClientIP` affinity hit (when cached target is valid for the service).
      3. Endpoint load balancing (`k = 1` or `rng % k`), updating `@affinity` on miss.
      4. No-endpoint `Drop` (Local) / `Reject` (Cluster), active ClusterIP undefined-port `Reject`,
         unallocated ServiceCIDR `Drop`, else `Pass`. -/
def k8sRouteStateful (snap : ClusterSnapshot) (aff : AffinityCache) (rng : Nat) (p : Packet) :
    RoutingOutcome × AffinityCache :=
  let isExt := isExternalSrc snap.podCidrs p.srcIp
  let ak : AffinityKey := { key := p.serviceKey, srcIp := p.srcIp }
  match snap.services.find? (fun s => s.key == p.serviceKey) with
  | some svc =>
    if isExt && !sourceAllowed svc.sourceRanges p.srcIp then
      (.drop, aff)
    else
      let eps := selectEndpoints svc isExt
      match eps with
      | [] =>
        match activePolicy svc isExt with
        | .local => (.drop, aff)
        | .cluster => (.reject, aff)
      | [ep] =>
        let t := toTarget ep
        match affinityTimeoutOf svc with
        | some _ =>
          match lookupMap aff ak with
          | some cached =>
            if (eps.map toTarget).contains cached then
              (.dnat cached.epIp cached.epPort (needsMasq p.srcIp isExt cached.epIp cached.epIsLocal), aff)
            else
              (.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), upsertMap aff ak t)
          | none =>
            (.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), upsertMap aff ak t)
        | none =>
          (.dnat t.epIp t.epPort (needsMasq p.srcIp isExt t.epIp t.epIsLocal), aff)
      | ep1 :: ep2 :: rest =>
        let all := ep1 :: ep2 :: rest
        let idx := rng % all.length
        have hidx : idx < all.length := Nat.mod_lt rng (by simp [all])
        let chosen := toTarget (all[idx]'hidx)
        match affinityTimeoutOf svc with
        | some _ =>
          match lookupMap aff ak with
          | some cached =>
            if (all.map toTarget).contains cached then
              (.dnat cached.epIp cached.epPort (needsMasq p.srcIp isExt cached.epIp cached.epIsLocal), aff)
            else
              (.dnat chosen.epIp chosen.epPort (needsMasq p.srcIp isExt chosen.epIp chosen.epIsLocal), upsertMap aff ak chosen)
          | none =>
            (.dnat chosen.epIp chosen.epPort (needsMasq p.srcIp isExt chosen.epIp chosen.epIsLocal), upsertMap aff ak chosen)
        | none =>
          (.dnat chosen.epIp chosen.epPort (needsMasq p.srcIp isExt chosen.epIp chosen.epIsLocal), aff)
  | none =>
    if snap.services.any (fun s => s.clusterIp == p.dstIp) then
      (.reject, aff)
    else if snap.serviceCidrs.any (fun c => c.contains p.dstIp) then
      (.drop, aff)
    else
      (.pass, aff)

def k8sRoute (snap : ClusterSnapshot) (rng : Nat) (p : Packet) : RoutingOutcome :=
  (k8sRouteStateful snap [] rng p).1

def UniqueServiceKeys : List ServiceSpec → Prop
  | [] => True
  | s :: rest => (∀ s' ∈ rest, s'.key ≠ s.key) ∧ UniqueServiceKeys rest

def WellFormedSnapshot (snap : ClusterSnapshot) : Prop :=
  UniqueServiceKeys snap.services

end XProxy
