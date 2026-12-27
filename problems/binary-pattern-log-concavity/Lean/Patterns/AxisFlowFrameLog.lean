import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Patterns.AxisFlowFrameSlice

/-!
# Evaluating a power with a bounded logarithmic polynomial

Factor out the exponent times the root increment.
This coefficient remains bounded even as the slot
count tends to infinity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def frameLog (n : ℕ) (X : ℂ) :=
  ∑ i ∈ range n, (-X)^i/((i:ℂ)+1)

theorem frame_taylor (n : ℕ) (X : ℂ) :
    Complex.logTaylor (n+1) X = X*frameLog n X := by
  induction n with
  | zero => simp [Complex.logTaylor,frameLog]
  | succ n ih =>
    rw [Complex.logTaylor_succ (n+1),Pi.add_apply,ih,frameLog,frameLog,sum_range_succ,
      Nat.cast_add_one,pow_succ (-1:ℂ) (n+1),pow_succ (-1:ℂ) n,pow_succ X n,
      show -X = (-1:ℂ)*X by ring,mul_pow]
    ring

theorem frame_log_bound (hx : ‖X‖ ≤ 1/4) (hu : 0 ≤ u) (hh : u*‖X‖ ≤ 67) :
    ‖(u:ℂ)*Complex.log (1+X) - ((u:ℂ)*X)*frameLog 30 X‖ ≤ 1/10^17 := by
  have ht : ‖X‖ < 1 := by linarith only [hx]
  have hl := Complex.norm_log_sub_logTaylor_le 30 ht
  have hi : (1-‖X‖)⁻¹ ≤ 4/3 := by
    rw [inv_eq_one_div,div_le_iff₀ (sub_pos.mpr ht)]
    linarith only [hx]
  have hp : u*‖X‖^(30+1) ≤ 67*(1/4:ℝ)^30 := by
    rw [pow_succ' ‖X‖ 30,← mul_assoc]
    exact mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) hx 30) (by positivity) (by norm_num)
  have hv := mul_le_mul hp hi (inv_nonneg.mpr (sub_pos.mpr ht).le) (by positivity)
  rw [mul_assoc,← frame_taylor,← mul_sub,norm_mul,Complex.norm_of_nonneg hu]
  apply (mul_le_mul_of_nonneg_left hl hu).trans
  simp only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  linarith only [hv]

theorem frame_exp_diff (hx : ‖Complex.exp X‖ ≤ 1) (hh : ‖X-Y‖ ≤ 1/10^17) :
    ‖Complex.exp X-Complex.exp Y‖ ≤ 2/10^17 := by
  have ht : ‖Y-X‖ ≤ 1/10^17 := by rwa [norm_sub_rev]
  have hv := Complex.norm_exp_sub_one_le (ht.trans (by norm_num : (1:ℝ)/10^17 ≤ 1))
  have he : Complex.exp Y-Complex.exp X = Complex.exp X*(Complex.exp (Y-X)-1) := by
    rw [mul_sub,← Complex.exp_add,show X+(Y-X)=Y by ring,mul_one]
  rw [norm_sub_rev,he,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hx).trans
  linarith only [hv,ht]

end Patterns.Weighted.AxisFlow
