import Patterns.AxisBandPrevious
import Patterns.DimerSignFinite

/-!
# Retain two terms of the three-bit middle row

A comparison just with the highest coefficient loses a factor
that matters at moderate weights. Retaining one more coefficient
gives a gain that also grows with the score at fixed weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open DimerSign Finset

variable {p : Frame} {b : ℕ} {z : ℝ}

def gain (b : ℕ) (z : ℝ) := 1 + (b:ℝ)/(12*z)

theorem gain_pos (hz : 0 < z) (b : ℕ) : 0 < gain b z := by
  unfold gain
  positivity

theorem two_terms (hr : p.r=2*b+1) (hb : 1 ≤ b) (hz : 0 < z) :
    p.mid b*z^b + p.mid ((b:ℤ)-1)*z^(b-1) ≤ p.value z := by
  let f (i : ℕ) := p.mid i * z^i
  have hf (i : ℕ) : 0 ≤ f i := mul_nonneg (p.mid_nonneg _) (pow_nonneg hz.le _)
  calc
    _ = f b + f (b-1) := by unfold f; rw [Nat.cast_sub hb,Nat.cast_one]
    _ ≤ ∑ i ∈ range (b+1), f i := by
      rw [sum_range_succ,add_comm]
      exact add_le_add (single_le_sum (f:=f) (fun i _ => hf i)
        (mem_range.mpr (by omega))) le_rfl
    _ ≤ ∑ i ∈ range (p.r+1), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hf i)
    _ = _ := rfl

theorem value_gain (hr : p.r=2*b+1) (hz : 0 < z) :
    p.mid b*z^b * gain b z ≤ p.value z := by
  rcases eq_or_ne b 0 with rfl|hb
  · simpa [gain] using Frame.value_top hr hz
  have hb' : 1 ≤ b := by omega
  rw [gain,mul_add,mul_one]
  apply le_trans _ (two_terms hr hb' hz)
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right (previous_mid hr) (pow_nonneg hz.le b)
  rw [show z^b=z^(b-1)*z by rw [← pow_succ,Nat.sub_add_cancel hb']] at hh ⊢
  linarith only [hh]

theorem rate_gain (hr : p.r=2*b+1) (hz : 0 < z) :
    -p.normalized z / z * gain b z ^ 2 < p.topRate b := by
  have hm := Frame.middle_pos hr
  have hg := gain_pos hz b
  have hv := sq_pos_of_pos (p.all_pos hz)
  have hL := mul_pos (mul_pos hm (pow_pos hz b)) hg
  have hd := neg_pos.mpr (Frame.odd_negative hr)
  have hk : 0 < (p.k:ℝ)+1 := by positivity
  rw [Frame.normalized,← neg_div,← mul_neg,← Frame.rate_coeff hr]
  calc
    _ < (((p.k:ℝ)+1) * (-(p.coefficient p.r) * z^(2*b+1)) / (p.value z)^2) / z *
        gain b z ^ 2 :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Frame.odd_det hr hz) hk) hv) hz)
          (sq_pos_of_pos hg)
    _ ≤ (((p.k:ℝ)+1) * (-(p.coefficient p.r) * z^(2*b+1)) /
        (p.mid b*z^b * gain b z)^2) / z * gain b z ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL)
          (pow_le_pow_left₀ hL.le (value_gain hr hz) 2)) hz.le
    _ = _ := by
      rw [← principal (k:=(p.k:ℝ)+1) (d:=-p.coefficient p.r) hm hz b]
      have hp := pow_pos hz b
      field_simp

end Patterns.Weighted.AxisBand
