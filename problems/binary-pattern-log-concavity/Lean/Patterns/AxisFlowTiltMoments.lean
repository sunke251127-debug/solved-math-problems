import Mathlib.Algebra.Module.Submodule.LinearMap
import Patterns.AxisFlowTiltOffset

/-!
# Central moments for a positive sum of shifted rows

A positive linear functional can count all tilings,
including a prescribed shift. There is no normalization
and a binomial coefficient below its support contributes zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

abbrev OffsetSum := (ℕ → ℝ) →ₗ[ℝ] ℝ

def weightedRow (F : OffsetSum) (n s : ℕ) := F (shifted n s)

def geometric (q : ℝ) (a : ℕ) := q^a

theorem shifted_first (n s a : ℕ) :
    ((s:ℝ)+1)*shifted n (s+1) a = ((n:ℝ)-a-s)*shifted n s a := by
  by_cases ha : a ≤ n
  · simp only [shifted,if_pos ha]
    by_cases hs : s ≤ n-a
    · have he := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq (n-a) s)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hs,Nat.cast_sub ha] at he
      linarith only [he]
    simp [Nat.choose_eq_zero_of_lt (by omega : n-a < s),
      Nat.choose_eq_zero_of_lt (by omega : n-a < s+1)]
  simp [shifted,ha]

theorem shifted_second (n s a : ℕ) (x : ℝ) :
    ((n:ℝ)-a-s-x)^2*shifted n s a =
      ((s:ℝ)+1)*(((s+1:ℕ):ℝ)+1)*shifted n (s+1+1) a +
        (1-2*x)*((s:ℝ)+1)*shifted n (s+1) a + x^2*shifted n s a := by
  rw [mul_assoc ((s:ℝ)+1),shifted_first, mul_assoc (1-2*x),shifted_first,Nat.cast_succ,
      mul_left_comm ((s:ℝ)+1),shifted_first]
  ring

theorem weighted_around (F : OffsetSum) (n s : ℕ) (x : ℝ) :
    F (fun a : ℕ => ((n:ℝ)-a-s-x)^2*shifted n s a) = around (weightedRow F n) s x := by
  have he : (fun a : ℕ => ((n:ℝ)-a-s-x)^2*shifted n s a) =
      (((s:ℝ)+1)*(((s+1:ℕ):ℝ)+1)) • shifted n (s+1+1) +
        ((1-2*x)*((s:ℝ)+1)) • shifted n (s+1) + x^2 • shifted n s := by
    funext a
    exact shifted_second n s a x
  rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [around,weightedRow,firstMoment,smul_eq_mul,mul_assoc]

theorem weighted_residual (F : OffsetSum) (n s : ℕ) (M : ℝ) :
    F (residual n M * shifted n s) =
      around (weightedRow F n) s (M-s-1/2) := by
  rw [← weighted_around]
  congr 1
  funext a
  simp only [Pi.mul_apply,residual]
  ring

theorem weighted_nonneg {F : OffsetSum} (h : Monotone F) (n s : ℕ) (x : ℝ) :
    0 ≤ around (weightedRow F n) s x := by
  rw [← weighted_around,← F.map_zero]
  apply h
  intro a
  exact mul_nonneg (sq_nonneg _) (by unfold shifted; split <;> positivity)

end Patterns.Weighted.AxisFlow
