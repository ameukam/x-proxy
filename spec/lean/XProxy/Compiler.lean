import XProxy.K8sSpec
import XProxy.NftablesSem

namespace XProxy

/-! ### Flattened O(1)-Set Compiler (`ClusterSnapshot → NftTable`) -/

def buildRingEntries (path : PathKey) (eps : List Endpoint) (startSlot : Nat) : List (RingKey × Target) :=
  match eps with
  | [] => []
  | ep :: rest => ({ path := path, slot := startSlot }, toTarget ep) :: buildRingEntries path rest (startSlot + 1)

def compileFirewall : List ServiceSpec → List (ServiceKey × List Cidr)
  | [] => []
  | svc :: rest =>
    if svc.sourceRanges.isEmpty then
      compileFirewall rest
    else
      (svc.key, svc.sourceRanges) :: compileFirewall rest

def compileAffinityPath (svc : ServiceSpec) (isExternal : Bool) : List (PathKey × Nat) :=
  if (selectEndpoints svc isExternal).isEmpty then
    []
  else
    match affinityTimeoutOf svc with
    | some timeout => [({ key := svc.key, isExternal := isExternal }, timeout)]
    | none => []

def compileAffinity : List ServiceSpec → List (PathKey × Nat)
  | [] => []
  | svc :: rest =>
    compileAffinityPath svc false ++ compileAffinityPath svc true ++ compileAffinity rest

def compileSinglePath (svc : ServiceSpec) (isExternal : Bool) : List (PathKey × Target) :=
  match selectEndpoints svc isExternal with
  | [ep] => [({ key := svc.key, isExternal := isExternal }, toTarget ep)]
  | _ => []

def compileSingleEp : List ServiceSpec → List (PathKey × Target)
  | [] => []
  | svc :: rest =>
    compileSinglePath svc false ++ compileSinglePath svc true ++ compileSingleEp rest

def compileDispatchPath (svc : ServiceSpec) (isExternal : Bool) : List (PathKey × Nat) :=
  match selectEndpoints svc isExternal with
  | _ :: _ :: _ =>
    [({ key := svc.key, isExternal := isExternal }, (selectEndpoints svc isExternal).length)]
  | _ => []

def compileDispatch : List ServiceSpec → List (PathKey × Nat)
  | [] => []
  | svc :: rest =>
    compileDispatchPath svc false ++ compileDispatchPath svc true ++ compileDispatch rest

def compileRingPath (svc : ServiceSpec) (isExternal : Bool) : List (RingKey × Target) :=
  let eps := selectEndpoints svc isExternal
  match eps with
  | _ :: _ :: _ => buildRingEntries { key := svc.key, isExternal := isExternal } eps 0
  | _ => []

def compileRing : List ServiceSpec → List (RingKey × Target)
  | [] => []
  | svc :: rest =>
    compileRingPath svc false ++ compileRingPath svc true ++ compileRing rest

def compileNoEpDropPath (svc : ServiceSpec) (isExternal : Bool) : List PathKey :=
  if (selectEndpoints svc isExternal).isEmpty && activePolicy svc isExternal == .local then
    [{ key := svc.key, isExternal := isExternal }]
  else
    []

def compileNoEpDrop : List ServiceSpec → List PathKey
  | [] => []
  | svc :: rest =>
    compileNoEpDropPath svc false ++ compileNoEpDropPath svc true ++ compileNoEpDrop rest

def compileNoEpRejectPath (svc : ServiceSpec) (isExternal : Bool) : List PathKey :=
  if (selectEndpoints svc isExternal).isEmpty && activePolicy svc isExternal == .cluster then
    [{ key := svc.key, isExternal := isExternal }]
  else
    []

def compileNoEpReject : List ServiceSpec → List PathKey
  | [] => []
  | svc :: rest =>
    compileNoEpRejectPath svc false ++ compileNoEpRejectPath svc true ++ compileNoEpReject rest

def compileLbChains (dispatch : List (PathKey × Nat)) : List Nat :=
  dispatch.map Prod.snd

def compile (snap : ClusterSnapshot) : NftTable :=
  let dispatch := compileDispatch snap.services
  { firewallRanges := compileFirewall snap.services
    affinityTimeoutMap := compileAffinity snap.services
    singleEpMap := compileSingleEp snap.services
    dispatchVmap := dispatch
    epRingMap := compileRing snap.services
    noEpDropSet := compileNoEpDrop snap.services
    noEpRejectSet := compileNoEpReject snap.services
    clusterIpsSet := snap.services.map (fun s => s.clusterIp)
    serviceCidrsSet := snap.serviceCidrs
    podCidrsSet := snap.podCidrs
    lbChains := compileLbChains dispatch }

/-! ### Incremental Differential Netlink Planner (`planDiff`) -/

def diffMapOps {K V : Type} [BEq K] [BEq V]
    (mkDel : K → NetlinkOp) (mkAdd : K → V → NetlinkOp)
    (oldMap newMap : List (K × V)) : NetlinkBatch :=
  let dels := (oldMap.filter (fun p => (lookupMap newMap p.1).isNone)).map (fun p => mkDel p.1)
  let adds := (newMap.reverse.filter (fun p => lookupMap oldMap p.1 != some p.2)).map (fun p => mkAdd p.1 p.2)
  dels ++ adds

def diffSetOps {K : Type} [BEq K]
    (mkDel : K → NetlinkOp) (mkAdd : K → NetlinkOp)
    (oldSet newSet : List K) : NetlinkBatch :=
  let dels := (oldSet.filter (fun x => !newSet.contains x)).map mkDel
  let adds := (newSet.filter (fun x => !oldSet.contains x)).map mkAdd
  dels ++ adds

/-- Computes minimal incremental netlink batch transforming `oldTbl` into `newTbl`.
    Unchanged entries produce zero operations. -/
def planDiff (oldTbl newTbl : NftTable) : NetlinkBatch :=
  diffMapOps NetlinkOp.delFirewall NetlinkOp.addFirewall oldTbl.firewallRanges newTbl.firewallRanges ++
  diffMapOps NetlinkOp.delAffinityTimeout NetlinkOp.addAffinityTimeout oldTbl.affinityTimeoutMap newTbl.affinityTimeoutMap ++
  diffMapOps NetlinkOp.delSingleEp NetlinkOp.addSingleEp oldTbl.singleEpMap newTbl.singleEpMap ++
  diffMapOps NetlinkOp.delDispatch NetlinkOp.addDispatch oldTbl.dispatchVmap newTbl.dispatchVmap ++
  diffMapOps NetlinkOp.delRingElem NetlinkOp.addRingElem oldTbl.epRingMap newTbl.epRingMap ++
  diffSetOps NetlinkOp.delNoEpDrop NetlinkOp.addNoEpDrop oldTbl.noEpDropSet newTbl.noEpDropSet ++
  diffSetOps NetlinkOp.delNoEpReject NetlinkOp.addNoEpReject oldTbl.noEpRejectSet newTbl.noEpRejectSet ++
  diffSetOps NetlinkOp.delClusterIp NetlinkOp.addClusterIp oldTbl.clusterIpsSet newTbl.clusterIpsSet ++
  diffSetOps NetlinkOp.delServiceCidr NetlinkOp.addServiceCidr oldTbl.serviceCidrsSet newTbl.serviceCidrsSet ++
  diffSetOps NetlinkOp.delPodCidr NetlinkOp.addPodCidr oldTbl.podCidrsSet newTbl.podCidrsSet ++
  diffSetOps NetlinkOp.delLbChain NetlinkOp.addLbChain oldTbl.lbChains newTbl.lbChains

end XProxy
