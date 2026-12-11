import XProxy.Policy
import XProxy.Proofs
import XProxy.Compiler

open XProxy

namespace XProxy.Oracle

abbrev Cursor := Array Nat × Nat

def nextNat (c : Cursor) : Except String (Nat × Cursor) :=
  let (arr, idx) := c
  if h : idx < arr.size then
    .ok (arr[idx]'h, (arr, idx + 1))
  else
    .error s!"unexpected end of tokens at index {idx}"

def nextBool (c : Cursor) : Except String (Bool × Cursor) := do
  let (v, c) ← nextNat c
  pure (v != 0, c)

def nextProto (c : Cursor) : Except String (Proto × Cursor) := do
  let (v, c) ← nextNat c
  match v with
  | 0 => pure (.tcp, c)
  | 1 => pure (.udp, c)
  | 2 => pure (.sctp, c)
  | _ => .error s!"invalid proto {v}"

def nextPolicy (c : Cursor) : Except String (TrafficPolicy × Cursor) := do
  let (v, c) ← nextNat c
  match v with
  | 0 => pure (.cluster, c)
  | 1 => pure (.local, c)
  | _ => .error s!"invalid policy {v}"

def nextList (n : Nat) (f : Cursor → Except String (α × Cursor)) (c : Cursor) :
    Except String (List α × Cursor) := do
  let mut acc : Array α := #[]
  let mut cur := c
  for _ in List.range n do
    let (x, cur') ← f cur
    acc := acc.push x
    cur := cur'
  pure (acc.toList, cur)

def parseCidr (c : Cursor) : Except String (Cidr × Cursor) := do
  let (base, c) ← nextNat c
  let (size, c) ← nextNat c
  pure ({ base, size }, c)

def parseEndpoint (c : Cursor) : Except String (Endpoint × Cursor) := do
  let (ip, c) ← nextNat c
  let (port, c) ← nextNat c
  let (ready, c) ← nextBool c
  let (terminating, c) ← nextBool c
  let (isLocal, c) ← nextBool c
  pure ({ ip, port, ready, terminating, isLocal }, c)

def parseService (c : Cursor) : Except String (ServiceSpec × Cursor) := do
  let (vip, c) ← nextNat c
  let (proto, c) ← nextProto c
  let (port, c) ← nextNat c
  let (clusterIp, c) ← nextNat c
  let (extPol, c) ← nextPolicy c
  let (intPol, c) ← nextPolicy c
  let (affTag, c) ← nextNat c
  let (affTimeout, c) ← nextNat c
  let sessionAffinity :=
    match affTag with
    | 0 => SessionAffinity.none
    | _ => SessionAffinity.clientIp affTimeout
  let (nRanges, c) ← nextNat c
  let (sourceRanges, c) ← nextList nRanges parseCidr c
  let (nEps, c) ← nextNat c
  let (endpoints, c) ← nextList nEps parseEndpoint c
  pure ({
    key := { vip, proto, port }
    clusterIp
    externalPolicy := extPol
    internalPolicy := intPol
    sessionAffinity
    sourceRanges
    endpoints
  }, c)

def parseSnapshot (c : Cursor) : Except String (ClusterSnapshot × Cursor) := do
  let (nPodCidrs, c) ← nextNat c
  let (podCidrs, c) ← nextList nPodCidrs parseCidr c
  let (nCidrs, c) ← nextNat c
  let (serviceCidrs, c) ← nextList nCidrs parseCidr c
  let (nSvcs, c) ← nextNat c
  let (services, c) ← nextList nSvcs parseService c
  pure ({ services, serviceCidrs, podCidrs }, c)

def parseAffinityEntry (c : Cursor) : Except String ((AffinityKey × Target) × Cursor) := do
  let (vip, c) ← nextNat c
  let (proto, c) ← nextProto c
  let (port, c) ← nextNat c
  let (srcIp, c) ← nextNat c
  let (epIp, c) ← nextNat c
  let (epPort, c) ← nextNat c
  let (epIsLocal, c) ← nextBool c
  pure (({ key := { vip, proto, port }, srcIp }, { epIp, epPort, epIsLocal }), c)

def parsePacket (c : Cursor) : Except String (Packet × Cursor) := do
  let (srcIp, c) ← nextNat c
  let (dstIp, c) ← nextNat c
  let (proto, c) ← nextProto c
  let (dstPort, c) ← nextNat c
  pure ({ srcIp, dstIp, proto, dstPort }, c)

def boolNat (b : Bool) : Nat := if b then 1 else 0

def protoNat : Proto → Nat
  | .tcp => 0
  | .udp => 1
  | .sctp => 2

def fmtOutcome : RoutingOutcome → String
  | .drop => "0"
  | .reject => "1"
  | .pass => "2"
  | .dnat ip port masq => s!"3 {ip} {port} {boolNat masq}"

def fmtAffinity (aff : AffinityCache) : String :=
  let parts := aff.map (fun (ak, t) =>
    s!"{ak.key.vip} {protoNat ak.key.proto} {ak.key.port} {ak.srcIp} {t.epIp} {t.epPort} {boolNat t.epIsLocal}")
  if parts.isEmpty then
    "0"
  else
    s!"{aff.length} " ++ String.intercalate " " parts

def parsePolicyTier (c : Cursor) : Except String (PolicyTier × Cursor) := do
  let (t, c) ← nextNat c
  match t with
  | 0 => pure (.admin, c)
  | 1 => pure (.networkPolicy, c)
  | _ => pure (.baseline, c)

def parsePolicyDir (c : Cursor) : Except String (PolicyDirection × Cursor) := do
  let (d, c) ← nextNat c
  pure (if d = 0 then .egress else .ingress, c)

def parsePolicyAct (c : Cursor) : Except String (PolicyAction × Cursor) := do
  let (a, c) ← nextNat c
  match a with
  | 0 => pure (.deny, c)
  | 1 => pure (.accept, c)
  | _ => pure (.pass, c)

def parsePolicyKey (c : Cursor) : Except String (PolicyKey × Cursor) := do
  let (dstIp, c) ← nextNat c
  let (srcIp, c) ← nextNat c
  let (p, c) ← nextNat c
  let (dstPort, c) ← nextNat c
  let proto := match p with | 0 => .tcp | 1 => .udp | _ => .sctp
  pure ({ dstIp, srcIp, proto, dstPort }, c)

def parsePolicyRule (c : Cursor) : Except String (PolicyRule × Cursor) := do
  let (tier, c) ← parsePolicyTier c
  let (direction, c) ← parsePolicyDir c
  let (priority, c) ← nextNat c
  let (key, c) ← parsePolicyKey c
  let (action, c) ← parsePolicyAct c
  pure ({ tier, direction, priority, key, action }, c)

def parsePolicySnap (c : Cursor) : Except String (PolicySnapshot × Cursor) := do
  let (nr, c) ← nextNat c
  let (rules, c) ← nextList nr parsePolicyRule c
  let (ne, c) ← nextNat c
  let (isolatedEgress, c) ← nextList ne nextNat c
  let (ni, c) ← nextNat c
  let (isolatedIngress, c) ← nextList ni nextNat c
  pure ({ rules, isolatedEgress, isolatedIngress }, c)

def fmtPolicyAct : PolicyAction → Nat
  | .deny => 0
  | .accept => 1
  | .pass => 2

def processPolicyLine (nums : Array Nat) : Except String String := do
  let c : Cursor := (nums, 0)
  let (s1, c) ← parsePolicySnap c
  let (s2, c) ← parsePolicySnap c
  let (k, _) ← parsePolicyKey c
  let t1 := compilePolicy s1
  let t2 := compilePolicy s2
  let a1 := evalPolicyNft t1 k
  let tDiff := applyPolicyBatch t1 (planPolicyDiff t1 t2)
  let a2 := evalPolicyNft tDiff k
  if a1 != evalPolicySpec s1 k || a2 != evalPolicySpec s2 k then
    .error "POLICY_ORACLE_MISMATCH"
  else
    pure s!"P {fmtPolicyAct a1} {fmtPolicyAct a2}"

def processLine (line : String) : Except String String := do
  let toks := line.splitOn " " |>.filter (fun s => !s.isEmpty)
  if toks.head? == some "P" then
    let mut nums : Array Nat := #[]
    for tok in toks.drop 1 do
      match tok.toNat? with
      | some n => nums := nums.push n
      | none => .error s!"non-numeric token '{tok}'"
    return ← processPolicyLine nums
  let mut nums : Array Nat := #[]
  for tok in toks do
    match tok.toNat? with
    | some n => nums := nums.push n
    | none => .error s!"non-numeric token '{tok}'"
  let c : Cursor := (nums, 0)
  let (snap1, c) ← parseSnapshot c
  let (snap2, c) ← parseSnapshot c
  let (nAff, c) ← nextNat c
  let (affRaw, c) ← nextList nAff parseAffinityEntry c
  let (rng1, c) ← nextNat c
  let (rng2, c) ← nextNat c
  let (pkt, _) ← parsePacket c

  let t1 := compile snap1
  -- Control plane reconciles dirty affinity cache before dataplane evaluation
  let aff0 := pruneAffinity t1 affRaw
  let (out1, aff1) := k8sRouteStateful snap1 aff0 rng1 pkt
  let (out2, _) := k8sRouteStateful snap1 aff1 rng2 pkt
  let t2 := compile snap2
  let tDiff := applyBatch t1 (planDiff t1 t2)
  let aff2 := pruneAffinity tDiff aff1
  let (out3, _) := evalNftStateful tDiff aff2 rng2 pkt

  -- Runtime sanity cross-check against theorem `compile_sound_stateful`
  let (nft1, nftAff1) := evalNftStateful t1 aff0 rng1 pkt
  let (k8s3, _) := k8sRouteStateful snap2 aff2 rng2 pkt
  if nft1 != out1 || nftAff1 != aff1 || out3 != k8s3 then
    .error "ORACLE_INTERNAL_MISMATCH"
  else
    pure s!"{fmtOutcome out1} | {fmtOutcome out2} | {fmtOutcome out3} | {fmtAffinity aff2}"

end XProxy.Oracle

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let content ← stdin.readToEnd
  for rawLine in content.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if !line.isEmpty then
      match XProxy.Oracle.processLine line with
      | .ok out => stdout.putStrLn out
      | .error err =>
        IO.eprintln s!"oracle error: {err}"
        IO.Process.exit 1
