import Patterns.AxisBandTwoTerms
import Patterns.AxisFailure
import Patterns.DimerSignCeiling

/-!
# A score-dependent bound for all three-bit centers

The cap applies after multiplying the loss by a factor
growing quadratically in score at fixed weight. At the first
cutoff its value suffices even at unit weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis DimerSign Low

variable {c : Center} {K b : ℕ} {z : ℝ}

theorem three_gain (hp : c.p=1) (hk : K ≤ c.k) (hz : 0 < z) :
    Excess.loss c z * gain (Excess.R c c.k / 2) z ^ 2 < DimerSign.cap K := by
  have hn (h : Excess.loss c z < 0) : Excess.loss c z *
      gain (Excess.R c c.k / 2) z ^ 2 < DimerSign.cap K :=
    (mul_neg_of_neg_of_pos h (sq_pos_of_pos (gain_pos hz _))).trans (cap_pos K)
  rcases lt_or_ge (Excess.excess c) 3 with hm|hm
  · exact hn (Excess.small hp hz hm)
  by_cases he : Excess.R c c.k%2=0
  · have h := even_gap hp hz (show Excess.R c c.k=2*(Excess.R c c.k/2) by omega)
    exact hn (div_neg_of_neg_of_pos (neg_neg_of_pos h) hz)
  let p := frame c hm
  let b := Excess.R c c.k/2
  have hr : Excess.R c c.k=2*b+1 := by unfold b; omega
  have hv := p.slack_pos
  have hd : p.slack = (((p.slack-1).toNat:ℤ)+1) := by omega
  have hl : K ≤ Excess.R c c.k := hk.trans (Nat.le_add_right _ _)
  rw [Excess.loss,literal_gap hp hz hm]
  exact (rate_gain (p:=p) (b:=b) hr hz).trans_le
    ((Frame.below_slope (p:=p) (b:=b) hr hd).trans
      (slope_cap (show K ≤ 2*b+1 by omega) (by omega) _))

theorem gain_scale (hb : 2 ≤ b) (hz : 1 ≤ z) :
    6/7 < ((4*z-2)/3/z) * gain b z ^ 2 := by
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hd : 0 ≤ (4*z-2)/3/z := div_nonneg (div_nonneg (by linarith) (by norm_num)) hz'.le
  have hu : 1+1/(3*z) ≤ gain b z ^ 2 := by
    have he : (2:ℝ) ≤ b := by exact_mod_cast hb
    have hl : 1/(3*z) ≤ 2*((b:ℝ)/(12*z)) := by
      field_simp <;> linarith
    unfold gain
    linarith only [hl,sq_nonneg ((b:ℝ)/(12*z))]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hu hd)
  have h : 8/9 ≤ ((4*z-2)/3/z) * (1+1/(3*z)) := by
    field_simp
    nlinarith only [hz,sq_nonneg (z-1)]
  exact lt_of_lt_of_le (by norm_num) h

theorem reference_one (z : ℝ) : reference 1 1 z ≤ (2-4*z)/3 := by
  unfold reference
  apply (min_le_right _ _).trans
  norm_num [show firstOddAtLeast 1 = 1 by decide,oddGap,scale,Switch.loss,Switch.pol]
  <;> linarith

theorem three_large (hp : c.p=1) (hk : 4 ≤ c.k) (hz : 1 ≤ z) :
    reference 1 1 z < c.gap z := by
  have hz' := zero_lt_one.trans_le hz
  have hr : 2 ≤ Excess.R c c.k/2 := by unfold Excess.R; omega
  have ht : DimerSign.cap 4 = 6/7 := by
    rw [cap_value (by decide),show firstOddAtLeast 4=5 by decide]
    norm_num
  have he := three_gain hp hk hz'
  rw [ht,Excess.loss] at he
  have hh := lt_of_mul_lt_mul_right (he.trans (gain_scale hr hz)) (sq_nonneg _)
  have hi := (div_lt_div_iff_of_pos_right hz').mp hh
  exact (reference_one z).trans_lt (by linarith only [hi])

end Patterns.Weighted.AxisBand
