import Patterns.AxisFlowContactBounds
import Patterns.AxisFlowLargeTrial
import Patterns.AxisFlowNearExit
import Patterns.AxisFlowPreciseEntrance

/-!
# One restricted contact for a third component

Use a finite ceiling large enough to see the second
failure close to an unrestricted pass. Both candidate
directions lie strictly below the first-order cap.
At large weight the back test now has a smaller target.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint LongPattern LastShift CriticalOrder Filter Set

variable {P K J : ℕ} {c : Center} {a b d z : ℝ}

def Tight (P K : ℕ) (z : ℝ) (c : Center) : Prop :=
  Bounds P K z c ∧
    ((Point P K .left z c ∧ Front c z ∧ ¬LongWord c) ∨
     (Point P K .right z c ∧ Back c z ∧ 756*((max P 55:ℕ):ℝ)^2 < z ∧
       (10^28 ≤ z/(P:ℝ)^2 → c.gap z < 1/5)))

theorem tight_detail (hp : 1 ≤ P) (hh : High P K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ d ∈ valid P K, ∃ z < d, 0 < firstCoeff P (firstOddAtLeast K) z ∧
      ∃ c : Center, (c.p < 55 ∧ (Point P K .left z c ∨ Point P K .right z c)) ∨
        (Tight P K z c ∧ (90000 ≤ K → fall c.gap z < 1/10^12 ∨ 1/4 < fall c.gap z)) := by
  have hk := hh.1
  have hk' : 1 ≤ K := by omega
  obtain ⟨b,hb,hb',d,hd,he⟩ := near_exit hp hk' hn
  obtain ⟨J,⟨u,v,i,l,hu,hv,ht,hvd,hi,hl⟩,hj⟩ :=
    ((he (2*b) (by linarith)).and (eventually_ge_atTop (firstOddAtLeast K))).exists
  have hc := window_cap hp hk' hj (valid_subset hp hk' hj hd)
  have hpos : ∀ x : ℝ, 0 ≤ x → x < d → 0 < firstCoeff P (firstOddAtLeast K) x :=
    fun _ hx hxd => hc.2.trans_lt (coeff_strict hp (firstOddAtLeast_pos K hk') hx hc.1 hxd)
  refine ⟨d,hd,?_⟩
  rcases high_separation hp hh hb' hb with ⟨hu',hs⟩|⟨hu',hs⟩
  · have hud := (hu.trans hv).trans_lt hvd
    have h := hi.point hp hk' hj
    refine ⟨u,hud,hpos u h.1.1 hud,i,?_⟩
    rcases lt_or_ge i.p 55 with hw|hw
    · exact .inl ⟨hw,.inl h⟩
    have hf := front_test hp hk hj hw hi hu hu' hs
    have hr := point_bounds hp hk hw h
    refine .inr ⟨⟨hr,.inl ⟨h,hf,fun ha => hf.1.not_ge (hr.2.2.2.2.2 ha).2.2.1.le⟩⟩,?_⟩
    intro ht'
    exact .inl ((hi.before hp hk' hu).1.trans_lt (precise_drop hp ht' hb' hu'.le))
  have h := hl.point hp hk' hj
  refine ⟨v,hvd,hpos v h.1.1 hvd,l,?_⟩
  rcases lt_or_ge l.p 55 with hw|hw
  · exact .inl ⟨hw,.inr h⟩
  have ht' := back_test hp hk h hb hb' hv hu' hs
  exact .inr ⟨⟨point_bounds hp hk hw h,.inr ⟨h,ht',
    hu'.trans_le hv,fun hx => h.2.2.1.2.2.le.trans_lt (large_value hp hb hv ht.le hx)⟩⟩,
    fun _ => .inr ht'.2.1⟩

theorem tight (hp : 1 ≤ P) (hh : High P K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ d ∈ valid P K, ∃ z < d, 0 < firstCoeff P (firstOddAtLeast K) z ∧
      ∃ c : Center, (c.p < 55 ∧ (Point P K .left z c ∨ Point P K .right z c)) ∨
        Tight P K z c := by
  obtain ⟨d,hd,z,hz,hf,c,hc⟩ := tight_detail hp hh hn
  exact ⟨d,hd,z,hz,hf,c,hc.imp id (fun e => e.1)⟩

theorem tight_wide (hp : 55 ≤ P) (hk : 278 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ z, 0 < firstCoeff P (firstOddAtLeast K) z ∧ ∃ c : Center, Tight P K z c := by
  obtain ⟨_,_,z,_,hz,c,h|h⟩ := tight (by omega : 1 ≤ P) ⟨hk,Or.inl hp⟩ hn
  · have hw : P ≤ c.p := h.2.elim (fun e => e.2.2.1.1.1) (fun e => e.2.2.1.1.1)
    exact (h.1.not_ge (hp.trans hw)).elim
  exact ⟨z,hz,c,h⟩

end Patterns.Weighted.AxisFlow
