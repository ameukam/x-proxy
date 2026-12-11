import Aeneas
import ProxyCore.Types
import ProxyCore.Funs

open Aeneas Aeneas.Std Result ControlFlow
open ProxyCore

namespace ProxyCore.Proofs

/-- Pure specification of CIDR half-open interval containment matching `XProxy.Cidr.contains`. -/
def cidrContainsSpec (c : verified.Cidr) (ip : Std.U32) : Bool :=
  decide (c.base.val ≤ ip.val ∧ ip.val - c.base.val < c.size.val)

/-- Panic-freedom, underflow-freedom, and exact refinement of Rust `verified::cidr_contains`. -/
@[step]
theorem cidr_contains_spec (c : verified.Cidr) (ip : Std.U32) :
    verified.cidr_contains c ip ⦃ b => b = cidrContainsSpec c ip ⦄ := by
  unfold verified.cidr_contains cidrContainsSpec
  split
  · step as ⟨diff, hdiff⟩
    have hge : c.base.val ≤ ip.val := by scalar_tac
    have hsub : diff.val = ip.val - c.base.val := by scalar_tac
    by_cases hlt : ip.val - c.base.val < c.size.val
    · have hlt' : diff < c.size := by scalar_tac
      simp [hge, hlt, hlt']
    · have hlt' : ¬ (diff < c.size) := by scalar_tac
      simp [hge, hlt, hlt']
  · have hnot : ¬ (c.base.val ≤ ip.val) := by scalar_tac
    simp [hnot]

/-- Panic-freedom and zero division-by-zero proof for Rust `verified::select_ring_slot`. -/
@[step]
theorem select_ring_slot_spec (rng count : Std.U32) :
    verified.select_ring_slot rng count ⦃ res =>
      match res with
      | some slot => count.val > 0 ∧ slot.val = rng.val % count.val ∧ slot.val < count.val
      | none => count.val = 0 ⦄ := by
  unfold verified.select_ring_slot
  split
  · have hpos : count.val > 0 := by scalar_tac
    step as ⟨rem, hrem⟩
    refine ⟨hpos, ?_, ?_⟩
    · scalar_tac
    · have : rem.val = rng.val % count.val := by scalar_tac
      rw [this]
      exact Nat.mod_lt rng.val hpos
  · simp only [WP.spec_ok]
    scalar_tac

/-- Panic-freedom and exact refinement of Rust `verified::needs_masq`. -/
@[step]
theorem needs_masq_spec (src_ip : Std.U32) (is_ext : Bool) (ep_ip : Std.U32) (ep_is_local : Bool) :
    verified.needs_masq src_ip is_ext ep_ip ep_is_local ⦃ b =>
      b = (decide (src_ip.val = ep_ip.val) || (is_ext && !ep_is_local)) ⦄ := by
  unfold verified.needs_masq
  split
  · have heq : src_ip.val = ep_ip.val := by scalar_tac
    simp [heq]
  · have hne : src_ip.val ≠ ep_ip.val := by scalar_tac
    split
    · cases ep_is_local <;> simp_all
    · cases is_ext <;> simp_all

/-- Panic-freedom and exact refinement of Rust `verified::active_policy`. -/
@[step]
theorem active_policy_spec (ext_pol int_pol : verified.TrafficPolicy) (is_ext : Bool) :
    verified.active_policy ext_pol int_pol is_ext ⦃ pol =>
      pol = if is_ext then ext_pol else int_pol ⦄ := by
  unfold verified.active_policy
  cases is_ext <;> simp

/-- Panic-freedom and exact refinement of Rust `verified::affinity_timeout_of`. -/
@[step]
theorem affinity_timeout_of_spec (aff : verified.SessionAffinity) :
    verified.affinity_timeout_of aff ⦃ res =>
      match aff with
      | .None => res = none
      | .ClientIp t =>
        if t.val > 0 then res = some t else res = none ⦄ := by
  unfold verified.affinity_timeout_of
  cases aff with
  | None => simp
  | ClientIp t =>
    dsimp only
    split
    · have hpos : t.val > 0 := by scalar_tac
      simp [hpos]
    · have hzero : ¬ (t.val > 0) := by scalar_tac
      simp [hzero]

/-- Panic-freedom and field preservation of Rust `verified::to_target`. -/
@[step]
theorem to_target_spec (ep : verified.Endpoint) :
    verified.to_target ep ⦃ t =>
      t.ep_ip = ep.ip ∧ t.ep_port = ep.port ∧ t.ep_is_local = ep.is_local ⦄ := by
  unfold verified.to_target
  simp

/-- Termination, bounds-check panic freedom, and exact refinement of Rust loop `verified::is_external_src_loop`. -/
@[step]
theorem is_external_src_loop_spec
    (pod_cidrs : Slice verified.Cidr) (src_ip : Std.U32)
    (i : Std.Usize) (matched : Bool)
    (hi : i.val ≤ pod_cidrs.val.length)
    (hinv : matched = (pod_cidrs.val.take i.val).any (fun c => cidrContainsSpec c src_ip)) :
    verified.is_external_src_loop pod_cidrs src_ip i matched ⦃ res =>
      res = pod_cidrs.val.any (fun c => cidrContainsSpec c src_ip) ⦄ := by
  unfold verified.is_external_src_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Std.Usize × Bool) => pod_cidrs.val.length - s.1.val)
    (inv := fun (s : Std.Usize × Bool) =>
      s.1.val ≤ pod_cidrs.val.length ∧
      s.2 = (pod_cidrs.val.take s.1.val).any (fun c => cidrContainsSpec c src_ip))
  · intro ⟨idx, m⟩ ⟨hidx, hm⟩
    dsimp only at hidx hm
    unfold verified.is_external_src_loop.body
    dsimp only
    split
    · split
      · simp only [WP.spec_ok]
        have hmt : (pod_cidrs.val.take idx.val).any (fun c => cidrContainsSpec c src_ip) = true := by
          rw [← hm]; assumption
        rcases List.any_eq_true.mp hmt with ⟨c, hc_take, hcc⟩
        have hc_all : c ∈ pod_cidrs.val := List.mem_of_mem_take hc_take
        have hall : pod_cidrs.val.any (fun c => cidrContainsSpec c src_ip) = true :=
          List.any_eq_true.mpr ⟨c, hc_all, hcc⟩
        rw [hall]; assumption
      · have hlt : idx.val < pod_cidrs.val.length := by scalar_tac
        step as ⟨c, hc⟩
        step as ⟨b, hb⟩
        have htake : pod_cidrs.val.take (idx.val + 1) = pod_cidrs.val.take idx.val ++ [c] := by
          rw [List.take_succ_eq_append_getElem hlt]
          have hc_eq : c = pod_cidrs.val[idx.val]'hlt := by simp_all
          rw [hc_eq]
        split
        · step as ⟨idx2, hidx2⟩
          have hle2 : idx2.val ≤ pod_cidrs.val.length := by scalar_tac
          have hdecr : pod_cidrs.val.length - idx2.val < pod_cidrs.val.length - idx.val := by scalar_tac
          have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
          refine ⟨hle2, ?_, hdecr⟩
          rw [hidx_eq, htake, List.any_append]
          simp_all
        · step as ⟨idx2, hidx2⟩
          have hle2 : idx2.val ≤ pod_cidrs.val.length := by scalar_tac
          have hdecr : pod_cidrs.val.length - idx2.val < pod_cidrs.val.length - idx.val := by scalar_tac
          have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
          refine ⟨hle2, ?_, hdecr⟩
          rw [hidx_eq, htake, List.any_append, ← hm]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          have hbf : cidrContainsSpec c src_ip = false := by
            cases hcv : cidrContainsSpec c src_ip <;> simp_all
          simp [hbf]
    · simp only [WP.spec_ok]
      have heq_len : idx.val = pod_cidrs.val.length := by scalar_tac
      rw [hm, heq_len, List.take_length]
  · exact ⟨hi, hinv⟩

/-- Panic-freedom, termination, and exact refinement of Rust `verified::is_external_src`
    against `XProxy.isExternalSrc`. -/
@[step]
theorem is_external_src_spec (pod_cidrs : Slice verified.Cidr) (src_ip : Std.U32) :
    verified.is_external_src pod_cidrs src_ip ⦃ res =>
      res = !(pod_cidrs.val.any (fun c => cidrContainsSpec c src_ip)) ⦄ := by
  unfold verified.is_external_src
  step as ⟨matched, hmatched⟩
  · simp
  · rw [hmatched]
    cases ((pod_cidrs.val).any fun c => cidrContainsSpec c src_ip) <;> rfl
/-- Termination, bounds-check panic freedom, and exact refinement of Rust loop `verified::source_allowed_loop`. -/
@[step]
theorem source_allowed_loop_spec
    (ranges : Slice verified.Cidr) (src_ip : Std.U32)
    (i : Std.Usize) (allowed : Bool)
    (hi : i.val ≤ ranges.val.length)
    (hinv : allowed = (ranges.val.take i.val).any (fun c => cidrContainsSpec c src_ip)) :
    verified.source_allowed_loop ranges src_ip i allowed ⦃ res =>
      res = ranges.val.any (fun c => cidrContainsSpec c src_ip) ⦄ := by
  unfold verified.source_allowed_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Std.Usize × Bool) => ranges.val.length - s.1.val)
    (inv := fun (s : Std.Usize × Bool) =>
      s.1.val ≤ ranges.val.length ∧
      s.2 = (ranges.val.take s.1.val).any (fun c => cidrContainsSpec c src_ip))
  · intro ⟨idx, m⟩ ⟨hidx, hm⟩
    dsimp only at hidx hm
    unfold verified.source_allowed_loop.body
    dsimp only
    split
    · split
      · simp only [WP.spec_ok]
        have hmt : (ranges.val.take idx.val).any (fun c => cidrContainsSpec c src_ip) = true := by
          rw [← hm]; assumption
        rcases List.any_eq_true.mp hmt with ⟨c, hc_take, hcc⟩
        have hc_all : c ∈ ranges.val := List.mem_of_mem_take hc_take
        have hall : ranges.val.any (fun c => cidrContainsSpec c src_ip) = true :=
          List.any_eq_true.mpr ⟨c, hc_all, hcc⟩
        rw [hall]; assumption
      · have hlt : idx.val < ranges.val.length := by scalar_tac
        step as ⟨c, hc⟩
        step as ⟨b, hb⟩
        have htake : ranges.val.take (idx.val + 1) = ranges.val.take idx.val ++ [c] := by
          rw [List.take_succ_eq_append_getElem hlt]
          have hc_eq : c = ranges.val[idx.val]'hlt := by simp_all
          rw [hc_eq]
        split
        · step as ⟨idx2, hidx2⟩
          have hle2 : idx2.val ≤ ranges.val.length := by scalar_tac
          have hdecr : ranges.val.length - idx2.val < ranges.val.length - idx.val := by scalar_tac
          have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
          refine ⟨hle2, ?_, hdecr⟩
          rw [hidx_eq, htake, List.any_append]
          simp_all
        · step as ⟨idx2, hidx2⟩
          have hle2 : idx2.val ≤ ranges.val.length := by scalar_tac
          have hdecr : ranges.val.length - idx2.val < ranges.val.length - idx.val := by scalar_tac
          have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
          refine ⟨hle2, ?_, hdecr⟩
          rw [hidx_eq, htake, List.any_append, ← hm]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          have hbf : cidrContainsSpec c src_ip = false := by
            cases hcv : cidrContainsSpec c src_ip <;> simp_all
          simp [hbf]
    · simp only [WP.spec_ok]
      have heq_len : idx.val = ranges.val.length := by scalar_tac
      rw [hm, heq_len, List.take_length]
  · exact ⟨hi, hinv⟩

/-- Panic-freedom, termination, and exact refinement of Rust `verified::source_allowed`
    against `XProxy.sourceAllowed`. -/
@[step]
theorem source_allowed_spec (ranges : Slice verified.Cidr) (src_ip : Std.U32) :
    verified.source_allowed ranges src_ip ⦃ res =>
      res = if ranges.val.isEmpty then true else ranges.val.any (fun c => cidrContainsSpec c src_ip) ⦄ := by
  unfold verified.source_allowed
  step as ⟨empty, hempty⟩
  split
  · have hlen : ranges.val.length = 0 := by simp_all
    have hnil : ranges.val = [] := List.eq_nil_of_length_eq_zero hlen
    simp [hnil]
  · step
    · simp
    · have hne : ranges.val.isEmpty = false := by
        cases h : ranges.val with
        | nil => simp_all
        | cons _ _ => rfl
      simp_all

def localOkSpec (ep : verified.Endpoint) (policy : verified.TrafficPolicy) : Bool :=
  match policy with
  | verified.TrafficPolicy.Cluster => true
  | verified.TrafficPolicy.Local => ep.is_local

def selectEndpointsSpec (eps : List verified.Endpoint) (policy : verified.TrafficPolicy) :
    List verified.Endpoint :=
  let ready := eps.filter (fun ep => localOkSpec ep policy && ep.ready)
  if ready.isEmpty then
    eps.filter (fun ep => localOkSpec ep policy && !ep.ready && ep.terminating)
  else
    ready

/-- Termination, panic freedom, and exact refinement of Rust loop `verified::select_endpoints_slice_loop`. -/
@[step]
theorem select_endpoints_slice_loop_spec
    (endpoints : Slice verified.Endpoint) (policy : verified.TrafficPolicy)
    (ready terminating : alloc.vec.Vec verified.Endpoint) (i : Std.Usize)
    (hi : i.val ≤ endpoints.val.length)
    (hready : ready.val = (endpoints.val.take i.val).filter (fun ep => localOkSpec ep policy && ep.ready))
    (hterm : terminating.val = (endpoints.val.take i.val).filter (fun ep => localOkSpec ep policy && !ep.ready && ep.terminating)) :
    verified.select_endpoints_slice_loop endpoints policy ready terminating i ⦃ res =>
      res.1.val = endpoints.val.filter (fun ep => localOkSpec ep policy && ep.ready) ∧
      res.2.val = endpoints.val.filter (fun ep => localOkSpec ep policy && !ep.ready && ep.terminating) ⦄ := by
  unfold verified.select_endpoints_slice_loop
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec verified.Endpoint × alloc.vec.Vec verified.Endpoint × Std.Usize) =>
      endpoints.val.length - s.2.2.val)
    (inv := fun (s : alloc.vec.Vec verified.Endpoint × alloc.vec.Vec verified.Endpoint × Std.Usize) =>
      s.2.2.val ≤ endpoints.val.length ∧
      s.1.val = (endpoints.val.take s.2.2.val).filter (fun ep => localOkSpec ep policy && ep.ready) ∧
      s.2.1.val = (endpoints.val.take s.2.2.val).filter (fun ep => localOkSpec ep policy && !ep.ready && ep.terminating))
  · intro ⟨r, t, idx⟩ ⟨hidx, hr, ht⟩
    dsimp only at hidx hr ht
    unfold verified.select_endpoints_slice_loop.body
    dsimp only
    split
    · have hlt : idx.val < endpoints.val.length := by scalar_tac
      step as ⟨ep, hep⟩
      have htake : endpoints.val.take (idx.val + 1) = endpoints.val.take idx.val ++ [ep] := by
        rw [List.take_succ_eq_append_getElem hlt]
        have hep_eq : ep = endpoints.val[idx.val]'hlt := by simp_all
        rw [hep_eq]
      have hlocal_step : ∀ (lok : Bool),
          lok = localOkSpec ep policy →
          (do
            let (ready1, terminating1) ←
              if lok then
                if ep.ready then do
                  let ready2 ← alloc.vec.Vec.push r ep
                  ok (ready2, t)
                else do
                  let v ← if ep.terminating then alloc.vec.Vec.push t ep else ok t
                  ok (r, v)
              else ok (r, t)
            let i2 ← idx + 1#usize
            ok (ControlFlow.cont (ready1, terminating1, i2)))
          ⦃ (cf : ControlFlow
              (alloc.vec.Vec verified.Endpoint × alloc.vec.Vec verified.Endpoint × Std.Usize)
              (alloc.vec.Vec verified.Endpoint × alloc.vec.Vec verified.Endpoint)) =>
            match cf with
            | ControlFlow.done y =>
              y.1.val = endpoints.val.filter (fun ep => localOkSpec ep policy && ep.ready) ∧
              y.2.val = endpoints.val.filter (fun ep => localOkSpec ep policy && !ep.ready && ep.terminating)
            | ControlFlow.cont s' =>
              s'.2.2.val ≤ endpoints.val.length ∧
              s'.1.val = (endpoints.val.take s'.2.2.val).filter (fun e => localOkSpec e policy && e.ready) ∧
              s'.2.1.val = (endpoints.val.take s'.2.2.val).filter (fun e => localOkSpec e policy && !e.ready && e.terminating) ∧
              endpoints.val.length - s'.2.2.val < endpoints.val.length - idx.val ⦄ := by
        intro lok hlok
        have hr_len : r.val.length ≤ idx.val := by
          rw [hr]
          exact (List.length_filter_le _ _).trans (by simp [List.length_take])
        have ht_len : t.val.length ≤ idx.val := by
          rw [ht]
          exact (List.length_filter_le _ _).trans (by simp [List.length_take])
        split
        · split
          · have hpush_bound : r.val.length < Std.Usize.max := by scalar_tac
            step as ⟨r2, hr2⟩
            step as ⟨idx2, hidx2⟩
            have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
            refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
            · rw [hidx_eq, htake, List.filter_append, ← hr, hr2]
              simp_all
            · rw [hidx_eq, htake, List.filter_append, ← ht]
              simp_all
          · split
            · have hpush_bound : t.val.length < Std.Usize.max := by scalar_tac
              step as ⟨t2, ht2⟩
              step as ⟨idx2, hidx2⟩
              have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
              refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
              · rw [hidx_eq, htake, List.filter_append, ← hr]
                simp_all
              · rw [hidx_eq, htake, List.filter_append, ← ht, ht2]
                simp_all
            · step as ⟨idx2, hidx2⟩
              have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
              refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
              · rw [hidx_eq, htake, List.filter_append, ← hr]
                simp_all
              · rw [hidx_eq, htake, List.filter_append, ← ht]
                simp_all
        · step as ⟨idx2, hidx2⟩
          have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
          refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
          · rw [hidx_eq, htake, List.filter_append, ← hr]
            simp_all
          · rw [hidx_eq, htake, List.filter_append, ← ht]
            simp_all
      cases policy with
      | Cluster =>
        simp only [bind_ok]
        convert hlocal_step true rfl
        · rfl
        · cases ‹ControlFlow _ _› <;> rfl
      | Local =>
        simp only [bind_ok]
        convert hlocal_step ep.is_local rfl
        · rfl
        · cases ‹ControlFlow _ _› <;> rfl
    · simp only [WP.spec_ok]
      have heq_len : idx.val = endpoints.val.length := by scalar_tac
      rw [hr, ht, heq_len, List.take_length]
      exact ⟨rfl, rfl⟩
  · exact ⟨hi, hready, hterm⟩

/-- Panic-freedom, termination, and exact refinement of Rust `verified::select_endpoints_slice`
    against `XProxy.selectEndpoints`. -/
@[step]
theorem select_endpoints_slice_spec
    (endpoints : Slice verified.Endpoint) (policy : verified.TrafficPolicy) :
    verified.select_endpoints_slice endpoints policy ⦃ res =>
      res.val = selectEndpointsSpec endpoints.val policy ⦄ := by
  unfold verified.select_endpoints_slice
  step as ⟨r, t, hready, hterm⟩
  · simp
  · simp
  · step as ⟨empty, hempty⟩
    unfold selectEndpointsSpec
    split
    · have hlen : r.val.length = 0 := by simp_all
      have hnil : r.val = [] := List.eq_nil_of_length_eq_zero hlen
      have hfilt_nil : endpoints.val.filter (fun ep => localOkSpec ep policy && ep.ready) = [] := by
        rw [← hready, hnil]
      simp [hfilt_nil, hterm]
    · have hne : (endpoints.val.filter (fun ep => localOkSpec ep policy && ep.ready)).isEmpty = false := by
        rw [← hready]
        cases h : r.val with
        | nil => simp_all
        | cons _ _ => rfl
      simp [hne, hready]

/-- 128-bit mathematical value of a big-endian `(hi, lo)` IPv6 address. -/
def ipv6Val (hi lo : Std.U64) : Nat := hi.val * 2 ^ 64 + lo.val

/-- Pure 128-bit ordering specification for IPv6 addresses. -/
def ipv6LeSpec (a_hi a_lo b_hi b_lo : Std.U64) : Bool :=
  decide (ipv6Val a_hi a_lo ≤ ipv6Val b_hi b_lo)

/-- Pure 128-bit inclusive IPv6 CIDR containment specification. -/
def cidrV6ContainsSpec (c : verified.CidrV6) (ip_hi ip_lo : Std.U64) : Bool :=
  decide (ipv6Val c.start_hi c.start_lo ≤ ipv6Val ip_hi ip_lo ∧
          ipv6Val ip_hi ip_lo ≤ ipv6Val c.end_hi c.end_lo)

/-- Panic-freedom and exact 128-bit equivalence of Rust `verified::ipv6_le`. -/
@[step]
theorem ipv6_le_spec (a_hi a_lo b_hi b_lo : Std.U64) :
    verified.ipv6_le a_hi a_lo b_hi b_lo ⦃ b =>
      b = ipv6LeSpec a_hi a_lo b_hi b_lo ⦄ := by
  unfold verified.ipv6_le ipv6LeSpec ipv6Val
  have ha_lo : a_lo.val < 2 ^ 64 := a_lo.hBounds
  have hb_lo : b_lo.val < 2 ^ 64 := b_lo.hBounds
  split
  · have hlt : a_hi.val < b_hi.val := by scalar_tac
    simp; omega
  · split
    · have heq : a_hi.val = b_hi.val := by scalar_tac
      by_cases hlo : a_lo.val ≤ b_lo.val
      · have hle_u : a_lo <= b_lo := by scalar_tac
        simp [hle_u]; omega
      · have hgt_u : ¬ (a_lo <= b_lo) := by scalar_tac
        simp [hgt_u]; omega
    · have hgt : b_hi.val < a_hi.val := by scalar_tac
      simp; omega

/-- Panic-freedom and exact 128-bit equivalence of Rust `verified::cidr_v6_contains`. -/
@[step]
theorem cidr_v6_contains_spec (c : verified.CidrV6) (ip_hi ip_lo : Std.U64) :
    verified.cidr_v6_contains c ip_hi ip_lo ⦃ b =>
      b = cidrV6ContainsSpec c ip_hi ip_lo ⦄ := by
  unfold verified.cidr_v6_contains cidrV6ContainsSpec
  step as ⟨b1, hb1⟩
  unfold ipv6LeSpec at hb1
  split
  · step as ⟨b2, hb2⟩
    unfold ipv6LeSpec at hb2
    have h1 : ipv6Val c.start_hi c.start_lo ≤ ipv6Val ip_hi ip_lo := by
      have : decide (ipv6Val c.start_hi c.start_lo ≤ ipv6Val ip_hi ip_lo) = true := by simp_all
      exact of_decide_eq_true this
    by_cases h2 : ipv6Val ip_hi ip_lo ≤ ipv6Val c.end_hi c.end_lo
    · simp [hb2, h1, h2]
    · simp [hb2, h1, h2]
  · have h1 : ¬ (ipv6Val c.start_hi c.start_lo ≤ ipv6Val ip_hi ip_lo) := by
      have : decide (ipv6Val c.start_hi c.start_lo ≤ ipv6Val ip_hi ip_lo) = false := by
        cases h : decide (ipv6Val c.start_hi c.start_lo ≤ ipv6Val ip_hi ip_lo) <;> simp_all
      exact of_decide_eq_false this
    simp [h1]

/-- Termination, bounds-check panic freedom, and exact refinement of Rust loop
    `verified::is_external_src_v6_loop`. -/
@[step]
theorem is_external_src_v6_loop_spec
    (pod_cidrs : Slice verified.CidrV6) (src_hi src_lo : Std.U64)
    (i : Std.Usize) (matched : Bool)
    (hi : i.val ≤ pod_cidrs.val.length)
    (hinv : matched = (pod_cidrs.val.take i.val).any (fun c => cidrV6ContainsSpec c src_hi src_lo)) :
    verified.is_external_src_v6_loop pod_cidrs src_hi src_lo i matched ⦃ res =>
      res = pod_cidrs.val.any (fun c => cidrV6ContainsSpec c src_hi src_lo) ⦄ := by
  unfold verified.is_external_src_v6_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Std.Usize × Bool) => pod_cidrs.val.length - s.1.val)
    (inv := fun (s : Std.Usize × Bool) =>
      s.1.val ≤ pod_cidrs.val.length ∧
      s.2 = (pod_cidrs.val.take s.1.val).any (fun c => cidrV6ContainsSpec c src_hi src_lo))
  · intro ⟨idx, m⟩ ⟨hidx, hm⟩
    dsimp only at hidx hm
    unfold verified.is_external_src_v6_loop.body
    dsimp only
    split
    · split
      · simp only [WP.spec_ok]
        have hmt : (pod_cidrs.val.take idx.val).any (fun c => cidrV6ContainsSpec c src_hi src_lo) = true := by
          rw [← hm]; assumption
        rcases List.any_eq_true.mp hmt with ⟨c, hc_take, hcc⟩
        have hc_all : c ∈ pod_cidrs.val := List.mem_of_mem_take hc_take
        have hall : pod_cidrs.val.any (fun c => cidrV6ContainsSpec c src_hi src_lo) = true :=
          List.any_eq_true.mpr ⟨c, hc_all, hcc⟩
        rw [hall]; assumption
      · have hlt : idx.val < pod_cidrs.val.length := by scalar_tac
        step as ⟨c, hc⟩
        step as ⟨b, hb⟩
        have htake : pod_cidrs.val.take (idx.val + 1) = pod_cidrs.val.take idx.val ++ [c] := by
          rw [List.take_succ_eq_append_getElem hlt]
          have hc_eq : c = pod_cidrs.val[idx.val]'hlt := by simp_all
          rw [hc_eq]
        split
        · step as ⟨idx2, hidx2⟩
          have hle2 : idx2.val ≤ pod_cidrs.val.length := by scalar_tac
          have hdecr : pod_cidrs.val.length - idx2.val < pod_cidrs.val.length - idx.val := by scalar_tac
          have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
          refine ⟨hle2, ?_, hdecr⟩
          rw [hidx_eq, htake, List.any_append]
          simp_all
        · step as ⟨idx2, hidx2⟩
          have hle2 : idx2.val ≤ pod_cidrs.val.length := by scalar_tac
          have hdecr : pod_cidrs.val.length - idx2.val < pod_cidrs.val.length - idx.val := by scalar_tac
          have hidx_eq : idx2.val = idx.val + 1 := by scalar_tac
          refine ⟨hle2, ?_, hdecr⟩
          rw [hidx_eq, htake, List.any_append, ← hm]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          have hbf : cidrV6ContainsSpec c src_hi src_lo = false := by
            cases hcv : cidrV6ContainsSpec c src_hi src_lo <;> simp_all
          simp [hbf]
    · simp only [WP.spec_ok]
      have heq_len : idx.val = pod_cidrs.val.length := by scalar_tac
      rw [hm, heq_len, List.take_length]
  · exact ⟨hi, hinv⟩

/-- Panic-freedom, termination, and exact 128-bit refinement of Rust `verified::is_external_src_v6`. -/
@[step]
theorem is_external_src_v6_spec (pod_cidrs : Slice verified.CidrV6) (src_hi src_lo : Std.U64) :
    verified.is_external_src_v6 pod_cidrs src_hi src_lo ⦃ res =>
      res = !(pod_cidrs.val.any (fun c => cidrV6ContainsSpec c src_hi src_lo)) ⦄ := by
  unfold verified.is_external_src_v6
  step as ⟨matched, hmatched⟩
  · simp
  · rw [hmatched]
    cases ((pod_cidrs.val).any fun c => cidrV6ContainsSpec c src_hi src_lo) <;> rfl

/-- Panic-freedom and exact 128-bit equivalence of Rust `verified::needs_masq_v6`. -/
@[step]
theorem needs_masq_v6_spec
    (src_hi src_lo : Std.U64) (is_ext : Bool) (ep_hi ep_lo : Std.U64) (ep_is_local : Bool) :
    verified.needs_masq_v6 src_hi src_lo is_ext ep_hi ep_lo ep_is_local ⦃ b =>
      b = (decide (ipv6Val src_hi src_lo = ipv6Val ep_hi ep_lo) || (is_ext && !ep_is_local)) ⦄ := by
  unfold verified.needs_masq_v6 ipv6Val
  have hs_lo : src_lo.val < 2 ^ 64 := src_lo.hBounds
  have he_lo : ep_lo.val < 2 ^ 64 := ep_lo.hBounds
  split
  · have hhi : src_hi.val = ep_hi.val := by scalar_tac
    split
    · have hlo : src_lo.val = ep_lo.val := by scalar_tac
      simp; left; omega
    · have hlo : src_lo.val ≠ ep_lo.val := by scalar_tac
      have hne : src_hi.val * 2 ^ 64 + src_lo.val ≠ ep_hi.val * 2 ^ 64 + ep_lo.val := by omega
      split
      · cases ep_is_local <;> simp_all
      · cases is_ext <;> simp_all
  · have hhi : src_hi.val ≠ ep_hi.val := by scalar_tac
    have hne : src_hi.val * 2 ^ 64 + src_lo.val ≠ ep_hi.val * 2 ^ 64 + ep_lo.val := by omega
    split
    · cases ep_is_local <;> simp_all
    · cases is_ext <;> simp_all
