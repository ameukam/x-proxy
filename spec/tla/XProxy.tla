------------------------------- MODULE XProxy -------------------------------
EXTENDS Naturals, FiniteSets

(***************************************************************************
 * Phase 1 TLA+ Specification of x-proxy Control Loop
 *
 * Models:
 *   - Authoritative kube-apiserver state (apiState, apiRV)
 *   - Optional Tier-1 Watch Relay cache (relayState, relayRV) for 65k-node fan-out
 *   - Node informer cache (informerState, informerRV) & watch drops / 410 Gone
 *   - Shadow committed table (shadowRules, committedGenId)
 *   - Kernel nf_tables state (kernelTable, kernelGenId, kernelTorn)
 *   - Kernel UDP/SCTP conntrack pinning & DNAT-before-flush ordering
 *   - External out-of-band nftables tampering (gen_id drift recovery)
 ***************************************************************************)

CONSTANTS
    Services,       \* Finite set of Service IDs
    Endpoints,      \* Finite set of Endpoint IDs
    MaxRV,          \* Upper bound on API mutations so liveness is checked on quiescence
    MaxFaults       \* Upper bound on transient fault injections (watch drops, drift)

VARIABLES
    apiState,       \* [Services -> SUBSET Endpoints]
    apiRV,          \* 0..MaxRV
    relayState,     \* [Services -> SUBSET Endpoints]
    relayRV,        \* 0..MaxRV
    informerState,  \* [Services -> SUBSET Endpoints]
    informerRV,     \* 0..MaxRV
    watchUp,        \* BOOLEAN
    shadowRules,    \* [Services -> SUBSET Endpoints]
    committedGenId, \* Nat
    kernelTable,    \* [Services -> SUBSET Endpoints]
    kernelGenId,    \* Nat
    kernelTorn,     \* BOOLEAN (must remain FALSE under atomic NFNL_MSG_BATCH)
    conntrack,      \* SUBSET (Services \X Endpoints)
    pendingFlush,   \* SUBSET (Services \X Endpoints)
    affinity,       \* SUBSET (Services \X Endpoints) (@affinity map)
    pendingAffPrune,\* BOOLEAN (post-commit TOCTOU affinity sweep scheduled)
    faultsLeft      \* 0..MaxFaults

vars == <<
    apiState, apiRV, relayState, relayRV, informerState, informerRV,
    watchUp, shadowRules, committedGenId, kernelTable, kernelGenId,
    kernelTorn, conntrack, pendingFlush, affinity, pendingAffPrune, faultsLeft
>>

EmptyTable == [s \in Services |-> {}]
AllPairs == Services \X Endpoints

TypeOK ==
    /\ apiState \in [Services -> SUBSET Endpoints]
    /\ apiRV \in 0..MaxRV
    /\ relayState \in [Services -> SUBSET Endpoints]
    /\ relayRV \in 0..MaxRV
    /\ informerState \in [Services -> SUBSET Endpoints]
    /\ informerRV \in 0..MaxRV
    /\ watchUp \in BOOLEAN
    /\ shadowRules \in [Services -> SUBSET Endpoints]
    /\ committedGenId \in Nat
    /\ kernelTable \in [Services -> SUBSET Endpoints]
    /\ kernelGenId \in Nat
    /\ kernelTorn \in BOOLEAN
    /\ conntrack \subseteq AllPairs
    /\ pendingFlush \subseteq AllPairs
    /\ affinity \subseteq AllPairs
    /\ pendingAffPrune \in BOOLEAN
    /\ faultsLeft \in 0..MaxFaults
Init ==
    /\ apiState = EmptyTable
    /\ apiRV = 0
    /\ relayState = EmptyTable
    /\ relayRV = 0
    /\ informerState = EmptyTable
    /\ informerRV = 0
    /\ watchUp = TRUE
    /\ shadowRules = EmptyTable
    /\ committedGenId = 0
    /\ kernelTable = EmptyTable
    /\ kernelGenId = 0
    /\ kernelTorn = FALSE
    /\ conntrack = {}
    /\ pendingFlush = {}
    /\ affinity = {}
    /\ pendingAffPrune = FALSE
    /\ faultsLeft = MaxFaults
-----------------------------------------------------------------------------
(* Control-plane and watch relay actions *)

ApiMutate(s, eps) ==
    /\ apiRV < MaxRV
    /\ eps # apiState[s]
    /\ apiState' = [apiState EXCEPT ![s] = eps]
    /\ apiRV' = apiRV + 1
    /\ UNCHANGED <<relayState, relayRV, informerState, informerRV, watchUp,
                   shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, conntrack, pendingFlush, affinity, pendingAffPrune, faultsLeft>>
RelaySync ==
    /\ relayRV < apiRV
    /\ relayState' = apiState
    /\ relayRV' = apiRV
    /\ UNCHANGED <<apiState, apiRV, informerState, informerRV, watchUp,
                   shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, conntrack, pendingFlush, affinity, pendingAffPrune, faultsLeft>>
NodeWatchDeliver ==
    /\ watchUp
    /\ informerRV < relayRV
    /\ informerState' = relayState
    /\ informerRV' = relayRV
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, watchUp,
                   shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, conntrack, pendingFlush, affinity, pendingAffPrune, faultsLeft>>
\* Models TCP watch disconnect or HTTP 410 Gone forcing relist.
WatchDrop ==
    /\ faultsLeft > 0
    /\ watchUp
    /\ watchUp' = FALSE
    /\ faultsLeft' = faultsLeft - 1
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, informerState, informerRV,
                   shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, conntrack, pendingFlush, affinity, pendingAffPrune>>
WatchReconnect ==
    /\ ~watchUp
    /\ watchUp' = TRUE
    /\ informerState' = relayState
    /\ informerRV' = relayRV
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV,
                   shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, conntrack, pendingFlush, affinity, pendingAffPrune, faultsLeft>>
-----------------------------------------------------------------------------
(* Dataplane packet pinning and netlink reconciliation actions *)

\* A packet arriving at nf_tables can only create a UDP/SCTP conntrack entry
\* for an endpoint currently reachable in kernelTable.
PacketPinConntrack(s, e) ==
    /\ e \in kernelTable[s]
    /\ <<s, e>> \notin conntrack
    /\ conntrack' = conntrack \cup {<<s, e>>}
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, informerState, informerRV,
                   watchUp, shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, pendingFlush, affinity, pendingAffPrune, faultsLeft>>

\* A packet arriving at nf_tables can record a dynamic @affinity entry for an
\* endpoint currently reachable in kernelTable (including in the TOCTOU window).
PacketPinAffinity(s, e) ==
    /\ e \in kernelTable[s]
    /\ <<s, e>> \notin affinity
    /\ affinity' = affinity \cup {<<s, e>>}
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, informerState, informerRV,
                   watchUp, shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, conntrack, pendingFlush, pendingAffPrune, faultsLeft>>
\* Fast path: O(1) gen_id matches committedGenId, so ListAll is skipped.
\* Atomically applies incremental diff (NFNL_MSG_BATCH) and enqueues removed
\* endpoints for conntrack flush strictly AFTER DNAT rules update.
IncrementalSyncCommit ==
    /\ kernelGenId = committedGenId
    /\ shadowRules # informerState
    /\ LET removed == { p \in AllPairs : p[2] \in shadowRules[p[1]] /\ p[2] \notin informerState[p[1]] }
           nextGen == kernelGenId + 1
       IN
       /\ kernelTable' = informerState
       /\ kernelGenId' = nextGen
       /\ shadowRules' = informerState
       /\ committedGenId' = nextGen
       /\ kernelTorn' = FALSE
       /\ pendingFlush' = pendingFlush \cup removed
       /\ pendingAffPrune' = TRUE
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, informerState, informerRV,
                   watchUp, conntrack, affinity, faultsLeft>>
\* External process tampers with the nftables table and increments kernel NFTA_GEN_ID.
ExternalDrift(s, eps) ==
    /\ faultsLeft > 0
    /\ eps # kernelTable[s]
    /\ kernelTable' = [kernelTable EXCEPT ![s] = eps]
    /\ kernelGenId' = kernelGenId + 1
    /\ faultsLeft' = faultsLeft - 1
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, informerState, informerRV,
                   watchUp, shadowRules, committedGenId, kernelTorn, conntrack,
                   pendingFlush, affinity, pendingAffPrune>>
\* Slow recovery path: gen_id mismatch triggers full reconciliation and
\* sweeps any stale endpoints not present in informerState.
DriftFullResync ==
    /\ kernelGenId # committedGenId
    /\ LET stale == { p \in AllPairs : p[2] \notin informerState[p[1]] }
           nextGen == kernelGenId + 1
       IN
       /\ kernelTable' = informerState
       /\ kernelGenId' = nextGen
       /\ shadowRules' = informerState
       /\ committedGenId' = nextGen
       /\ kernelTorn' = FALSE
       /\ pendingFlush' = pendingFlush \cup stale
       /\ pendingAffPrune' = TRUE
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, informerState, informerRV,
                   watchUp, conntrack, affinity, faultsLeft>>
\* Flushes a pending UDP/SCTP conntrack entry ONLY if the endpoint is no longer
\* routed by kernelTable (FlushAfterDNAT). If the endpoint was re-added before
\* flush ran, drops the obsolete flush request without disturbing active traffic.
FlushConntrack(p) ==
    /\ p \in pendingFlush
    /\ IF p[2] \notin kernelTable[p[1]]
       THEN /\ conntrack' = conntrack \ {p}
            /\ pendingFlush' = pendingFlush \ {p}
       ELSE /\ conntrack' = conntrack
            /\ pendingFlush' = pendingFlush \ {p}
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, informerState, informerRV,
                   watchUp, shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, affinity, pendingAffPrune, faultsLeft>>

\* Post-commit @affinity sweep closes the TOCTOU window: removes any @affinity
\* entry whose endpoint is no longer routed by kernelTable.
PostCommitAffinitySweep ==
    /\ pendingAffPrune
    /\ affinity' = { p \in affinity : p[2] \in kernelTable[p[1]] }
    /\ pendingAffPrune' = FALSE
    /\ UNCHANGED <<apiState, apiRV, relayState, relayRV, informerState, informerRV,
                   watchUp, shadowRules, committedGenId, kernelTable, kernelGenId,
                   kernelTorn, conntrack, pendingFlush, faultsLeft>>
-----------------------------------------------------------------------------
Next ==
    \/ \E s \in Services, eps \in SUBSET Endpoints : ApiMutate(s, eps)
    \/ RelaySync
    \/ NodeWatchDeliver
    \/ WatchDrop
    \/ WatchReconnect
    \/ \E s \in Services, e \in Endpoints : PacketPinConntrack(s, e)
    \/ \E s \in Services, e \in Endpoints : PacketPinAffinity(s, e)
    \/ IncrementalSyncCommit
    \/ \E s \in Services, eps \in SUBSET Endpoints : ExternalDrift(s, eps)
    \/ DriftFullResync
    \/ \E p \in AllPairs : FlushConntrack(p)
    \/ PostCommitAffinitySweep

Fairness ==
    /\ WF_vars(RelaySync)
    /\ WF_vars(NodeWatchDeliver)
    /\ WF_vars(WatchReconnect)
    /\ WF_vars(IncrementalSyncCommit)
    /\ WF_vars(DriftFullResync)
    /\ \A p \in AllPairs : WF_vars(FlushConntrack(p))
    /\ WF_vars(PostCommitAffinitySweep)
Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety Invariants *)

AtomicCommit == ~kernelTorn

ShadowRefinement ==
    (kernelGenId = committedGenId) => (shadowRules = kernelTable)

\* Action property: a conntrack entry is never deleted while kernelTable still routes to it.
FlushAfterDNAT ==
    \A p \in AllPairs :
        (p \in conntrack /\ p \notin conntrack') => (p[2] \notin kernelTable[p[1]])

FlushAfterDNATProp == [][FlushAfterDNAT]_vars

\* Action property: an @affinity entry is never pruned while kernelTable still routes to it.
AffinityPruneAfterDNAT ==
    \A p \in AllPairs :
        (p \in affinity /\ p \notin affinity') => (p[2] \notin kernelTable[p[1]])

AffinityPruneAfterDNATProp == [][AffinityPruneAfterDNAT]_vars

-----------------------------------------------------------------------------
(* Liveness Properties *)

EventualDataplaneConvergence ==
    <>[] (kernelTable = apiState)

DriftRecovery ==
    (kernelGenId # committedGenId) ~> (kernelGenId = committedGenId)

NoStaleUDPPinning ==
    <>[] (\A s \in Services, e \in Endpoints : (<<s, e>> \in conntrack) => (e \in apiState[s]))

NoStaleAffinity ==
    <>[] (\A s \in Services, e \in Endpoints : (<<s, e>> \in affinity) => (e \in apiState[s]))
=============================================================================
