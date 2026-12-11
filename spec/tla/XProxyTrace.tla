---------------------------- MODULE XProxyTrace ----------------------------
EXTENDS XProxy, Sequences, Json, TLC

(***************************************************************************
 * TLA+ Trace Validation Spec for Rust `proxy-runtime` Execution Traces
 *
 * Reads a real NDJSON execution trace emitted by `crates/proxy-runtime`
 * via TLC's built-in `Json!ndJsonDeserialize` and verifies that every step
 * conforms to `XProxy.tla` actions, gen_id progression, and safety/liveness
 * properties (including `FlushAfterDNATProp` and `NoStaleUDPPinning`).
 *
 * If any Rust event violates `XProxy.tla`, `TraceStep` disables before
 * `pc = Len(TraceLog) + 1`, causing TLC to fail with Deadlock / TraceAccepted
 * violation at the exact diverging step.
 ***************************************************************************)

CONSTANT TraceFile

VARIABLE pc

traceVars == <<vars, pc>>

TraceLog == ndJsonDeserialize(TraceFile)

SeqToSet(s) == { s[i] : i \in 1..Len(s) }

TraceInit ==
    /\ Init
    /\ pc = 1

TraceStep ==
    /\ pc <= Len(TraceLog)
    /\ LET ev == TraceLog[pc]
       IN
       /\ CASE ev.action = "ApiMutate" ->
                ApiMutate(ev.service, SeqToSet(ev.endpoints))
            [] ev.action = "RelaySync" ->
                RelaySync
            [] ev.action = "NodeWatchDeliver" ->
                NodeWatchDeliver
            [] ev.action = "WatchDrop" ->
                WatchDrop
            [] ev.action = "WatchReconnect" ->
                WatchReconnect
            [] ev.action = "PacketPinConntrack" ->
                PacketPinConntrack(ev.service, ev.endpoint)
            [] ev.action = "IncrementalSyncCommit" ->
                IncrementalSyncCommit /\ kernelGenId' = ev.gen_id
            [] ev.action = "ExternalDrift" ->
                ExternalDrift(ev.service, SeqToSet(ev.endpoints))
            [] ev.action = "DriftFullResync" ->
                DriftFullResync /\ kernelGenId' = ev.gen_id
            [] ev.action = "FlushConntrack" ->
                FlushConntrack(<<ev.service, ev.endpoint>>)
            [] OTHER ->
                FALSE
    /\ pc' = pc + 1

TraceDone ==
    /\ pc = Len(TraceLog) + 1
    /\ UNCHANGED traceVars

TraceNext ==
    TraceStep \/ TraceDone

TraceSpec ==
    /\ TraceInit
    /\ [][TraceNext]_traceVars
    /\ WF_traceVars(TraceStep)

TraceAccepted == <>(pc = Len(TraceLog) + 1)

=============================================================================
