import Patterns.AxisFlowPhaseWindow

/-!
# Uniform control of a separated coefficient

Only one damping factor is used to control
the integer displacement. The denominator
bound is the same in either root order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

theorem second_linear (hL : 1 ≤ L) (hr : (r:ℝ) ≤ L)
    (hw : 0 ≤ w) (hu : w ≤ 1) (hh : w*‖H‖ ≤ 28*L)
    (hj : ‖J‖ ≤ 16) :
    w*‖H+(r:ℂ)*J‖ ≤ 44*L := by
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans
  rw [norm_mul,Complex.norm_natCast]
  linarith only [hL,hh,hr,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_of_le_one_left (show 0 ≤ (r:ℝ)*‖J‖ by positivity) hu]

theorem second_bracket (ha : ‖A‖ ≤ R) (hs : ‖S‖ ≤ 2) (b : ℕ) :
    ‖A-S*(A+b)‖ ≤ 3*(R+b) := by
  have hb := norm_add_le A (b:ℂ)
  rw [Complex.norm_natCast] at hb
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  linarith only [ha,hb,Nat.cast_nonneg (α:=ℝ) b,
    mul_le_mul_of_nonneg_right hs (norm_nonneg (A+b))]

theorem second_bound (hL : 1 ≤ L) (hr : (r:ℝ) ≤ L) (ha : ‖A‖ ≤ R)
    (hw : 0 ≤ w) (hu : w ≤ 1) (hh : w*‖H‖ ≤ 28*L)
    (hj : ‖J/D‖ ≤ 16) (hs : ‖S/D‖ ≤ 2) (he : ‖U‖ ≤ 3) (b : ℕ) :
    w*‖waveCoeff S D A b R U J H r‖ ≤ 100*L^2*(R+b) := by
  have hr' := (norm_nonneg A).trans ha
  have hb : ‖A+(b:ℂ)‖ ≤ R+b := by
    simpa only [Complex.norm_natCast] using (norm_add_le A (b:ℂ)).trans
      (add_le_add ha le_rfl)
  have h₁ : w*‖(H+r*(J/D))*(A+b)‖ ≤ 44*L*(R+b) := by
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul (second_linear hL hr hw hu hh hj) hb (norm_nonneg _)
      (by linarith only [hL])
  have h₂ : w*‖U*(A-R)‖ ≤ 6*(R+b) := by
    apply (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    rw [norm_mul]
    have hh' := norm_sub_le A (R:ℂ)
    rw [Complex.norm_of_nonneg hr'] at hh'
    linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (A-R)),hh',ha,
      Nat.cast_nonneg (α:=ℝ) b]
  have h₃ : w*‖J/D*(A-S/D*(A+b))‖ ≤ 48*(R+b) := by
    apply (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_right hj (norm_nonneg (A-S/D*(A+b))),
      second_bracket ha hs b]
  have ht : 44*L+6+48 ≤ 100*L^2 := by linarith only [hL,sq_nonneg (L-1)]
  unfold waveCoeff
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans
  rw [mul_add]
  have h₄ := mul_le_mul_of_nonneg_left (norm_add_le ((H+r*(J/D))*(A+b)) (U*(A-R))) hw
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right ht (show 0 ≤ R+b by positivity)]

end Patterns.Weighted.AxisFlow
