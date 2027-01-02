import Patterns.AxisFlowWider
import Patterns.AxisPressureHigh

/-!
# Long words left in the two-interval problem

A front contact at a high cutoff has a strict length
bound. A long contact on the back can only be at the
original width, with odd slot count and scaled weight
above 506. These alternatives retain the point conditions.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low AxisBand AxisPressure LocalAxis

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

theorem wider_strict (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hw : P < c.p) (hp : 49 ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z) :
    reference P K z < c.gap z := by
  rcases Nat.mod_two_eq_zero_or_one (slotsAt c) with he|ho
  · exact (FiniteAxis.le_flat hc.2 P z).trans_lt (long_even hp hl he hz)
  exact wider_odd hP hK hc hw (by omega) hl ho hz

theorem long_contact (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z) (hl : LongWord c) :
    c.p=P ∧ slotsAt c%2=1 ∧ 506 < z/(c.p:ℝ)^2 := by
  refine ⟨?_,?_,?_⟩
  · exact (hc.1.eq_or_lt.resolve_right fun hw =>
      hg.not_gt (wider_strict hP hK hc hw (by omega) hl hz)).symm
  · exact (Nat.mod_two_eq_zero_or_one (slotsAt c)).resolve_left fun he =>
      hg.not_gt ((FiniteAxis.le_flat hc.2 P z).trans_lt (long_even (by omega) hl he hz))
  exact lt_of_not_ge fun hu => hg.not_gt (long_strict hP hK hc hp hk hl hz hu)

def Remaining (P K : ℕ) (d : ℝ) : Prop :=
  ∃ z ≤ d, ∃ c : Center, 55 ≤ c.p ∧ 278 ≤ c.k ∧ 2*c.k+c.p ≤ c.n+2 ∧
    0 < Space.coeff c c.k 1 ∧
    ((Point P K .left z c ∧ Front c z ∧ ¬LongWord c) ∨
     (Point P K .right z c ∧ Back c z ∧
      (LongWord c → c.p=P ∧ slotsAt c%2=1 ∧ 506 < z/(c.p:ℝ)^2)))

theorem remaining (hp : 1 ≤ P) (hh : High P K) (h : ¬AtMostTwo (valid P K)) :
    ∃ d ∈ valid P K, Return P K d ∨ Remaining P K d := by
  have hk : 1 ≤ K := le_trans (by decide : 1 ≤ 278) hh.1
  obtain ⟨d,hd,ht⟩ := high_obstruction hp hh h
  refine ⟨d,hd,ht.imp_right ?_⟩
  rintro ⟨z,hz,c,hp',hk',hn,hb,hu⟩
  refine ⟨z,hz,c,hp',hk',hn,hb,?_⟩
  rcases hu with ⟨hc,hf⟩|⟨hc,hf⟩
  · refine .inl ⟨hc,hf,fun hl => ?_⟩
    exact hc.2.2.1.2.2.le.not_gt (long_strict hp hk hc.2.2.1.1 hp' hk' hl hc.1.1 hf.1.le)
  exact .inr ⟨hc,hf,long_contact hp hk hc.2.2.1.1 hp' hk' hc.1.1 hc.2.2.1.2.2.le⟩

end Patterns.Weighted.AxisFlow
