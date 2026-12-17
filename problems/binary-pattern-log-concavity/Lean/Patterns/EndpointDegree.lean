import Patterns.LowSlope

/-! A moment estimate from the degree of the delay polynomial. -/

noncomputable section
namespace Patterns.Weighted.Endpoint
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {p n : ℕ} {B X : Coeffs}

theorem polynomial_support (m : Model Z) (p i n : ℕ) (hn : p*i < n) :
    polynomial m p i n = 0 := by
  induction i using Nat.strong_induction_on generalizing n with
  | h i ih =>
    match i with
    | 0 => simp [polynomial,parts,show n ≠ 0 by omega]
    | 1 =>
      simp only [Nat.mul_one] at hn
      simp [polynomial,capped,parts,show n ≠ 0 by omega,hn.not_ge]
    | i+2 =>
      have h1 : (capped p ⊛ polynomial m p (i+1)) n = 0 := by
        unfold convolve
        refine sum_eq_zero fun a _ => ?_
        by_cases h : a ≤ p
        · rw [ih (i+1) (by omega) _ (by
            rw [Nat.mul_add] at hn; rw [Nat.mul_add]; omega),mul_zero]
        simp [capped,h]
      have h2 : (point p ⊛ polynomial m p i) n = 0 := by
        rw [point_mul, if_pos (by rw [Nat.mul_add] at hn; omega : p ≤ n)]
        exact ih i (by omega) _ (by rw [Nat.mul_add] at hn; omega)
      rw [polynomial,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h1,h2,mul_zero,add_zero]

theorem tile_moment (m : Model Z) (p c i n : ℕ) :
    moment (tiles m p c i) n ≤ ((c+i:ℕ):ℝ)*(p+1:ℝ)*
      (tiles m p c i n+(unitPart ⊛ tiles m p c i) n) := by
  have hp (t : ℕ) : moment (polynomial m p i) t ≤
      ((((c+i:ℕ):ℝ)*p) • polynomial m p i) t := by
    simp only [moment, Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt t (p*i) with e|e
    · apply mul_le_mul_of_nonneg_right _ (polynomial_nn m p i t)
      have hu : p*i ≤ (c+i)*p := by
        rw [Nat.mul_comm (c+i)]
        exact Nat.mul_le_mul_left p (by omega)
      exact_mod_cast e.trans hu
    rw [polynomial_support m p i t e,mul_zero,mul_zero]
  have he := left_mono hp (free_nn (c+i)) n
  rw [delay_moment,scale_product,Pi.smul_apply,smul_eq_mul,← expansion] at he
  have hn := convolve_nn unit_kernel.nn (tiles_nn m p c i) n
  rw [moment]
  linarith only [he, mul_nonneg (show (0:ℝ) ≤ ((c+i:ℕ):ℝ)*p by positivity) hn]

theorem first_moment (h : Monotone B) (hz : B 0 = 0) (n : ℕ) :
    B n+(unitPart ⊛ B) n ≤ moment B n := by
  induction n with
  | zero => simp [moment,convolve,hz]
  | succ n ih =>
    rw [unit_step, moment, Nat.cast_succ]
    rw [moment] at ih
    linarith only [ih, mul_le_mul_of_nonneg_left (h (Nat.le_succ n))
      (Nat.cast_nonneg (α:=ℝ) n)]

theorem marker_upper (m : Model Z) (p c i n : ℕ) (h : Monotone B) (hz : B 0 = 0) :
    (B ⊛ moment (tiles m p c i)) n ≤
      ((c+i:ℕ):ℝ)*(p+1:ℝ)*(moment B ⊛ tiles m p c i) n := by
  have hn (t : ℕ) : 0 ≤ B t := hz ▸ h (Nat.zero_le t)
  have he : ∀ t, moment (tiles m p c i) t ≤
      ((((c+i:ℕ):ℝ)*(p+1:ℝ)) • (tiles m p c i+unitPart ⊛ tiles m p c i)) t :=
    tile_moment m p c i
  have hf : ∀ t, (B+unitPart ⊛ B) t ≤ moment B t := first_moment h hz
  have hl := right_mono he hn n
  have hr := left_mono hf (tiles_nn m p c i) n
  rw [right_scale, Length.add_right, Length.swap B unitPart,Pi.smul_apply,smul_eq_mul] at hl
  rw [Length.add_left,Length.assoc] at hr
  exact hl.trans (mul_le_mul_of_nonneg_left hr (by positivity))

end Patterns.Weighted.Endpoint
