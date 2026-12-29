import Patterns.AxisFlowRowProduct

/-!
# Summing the length inequalities

The triangular weights on the delayed row form precisely
the second prefix sum. The zero at the origin removes
the exceptional term of the natural-number shift.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem prefix_formula (F : Coeffs) (n : ℕ) :
    ∑ i ∈ range n, F i = (unitPart ⊛ F) n := by
  induction n with
  | zero => simp [convolve,unitPart]
  | succ n ih => rw [sum_range_succ,ih,unit_step]

theorem prefix_lag (hF : F 0=0) (n : ℕ) :
    ∑ i ∈ range (n+1), F (i-1) = (unitPart ⊛ F) n := by
  rw [sum_range_succ',show (0:ℕ)-1=0 by rfl,hF,add_zero,← prefix_formula]
  simp

theorem triangle_sum (hF : F 0=0) (n : ℕ) :
    ∑ i ∈ range n, ((n:ℝ)-i)*F (i-1) = (unitPart ⊛ unitPart ⊛ F) n := by
  induction n with
  | zero => simp [convolve,unitPart]
  | succ n ih =>
    have he (i : ℕ) : (((n+1:ℕ):ℝ)-i)*F (i-1) =
        ((n:ℝ)-i)*F (i-1)+F (i-1) := by push_cast; ring
    simp only [he,sum_add_distrib,prefix_lag hF]
    rw [sum_range_succ,sub_self,zero_mul,add_zero,ih,unit_step]

theorem local_bound (hf : Kernel F) (ht : Condition s F) (hij : i < j) :
    ((j:ℝ)-i)*F (i-1)*F j ≤
    (s:ℝ)*(F i*(unitPart ⊛ F) j-F j*(unitPart ⊛ F) i) := by
  have hx := ht i j hij.le
  rw [test_form _ hf.zero] at hx
  have hd : 0 ≤ (j:ℝ)-i-1 := by
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
    linarith
  have he : F (i-1)*F j ≤ F i*F (j-1) := by
    by_cases hi : 1 ≤ i
    · simpa only [Nat.sub_add_cancel hi,Nat.sub_add_cancel (show 1 ≤ j by omega)] using
        hf.cross (i-1) (j-1) 1 (by omega)
    · rw [show i-1=0 by omega,hf.zero,zero_mul]
      exact mul_nonneg (hf.nn _) (hf.nn _)
  linarith only [hx,mul_le_mul_of_nonneg_left he hd]

theorem factorial_bound (hf : Kernel F) (ht : Condition s F) (n : ℕ) :
    ((s:ℝ)+1)*F n*(unitPart ⊛ unitPart ⊛ F) n ≤
    (s:ℝ)*(unitPart ⊛ F) n^2 := by
  have hu := sum_le_sum (s:=range n) fun i hi => local_bound hf ht (mem_range.mp hi)
  rw [← sum_mul,triangle_sum hf.zero,← mul_sum,sum_sub_distrib,
    ← sum_mul,← mul_sum,prefix_formula,prefix_formula] at hu
  linarith only [hu]

end RowNewton

end Patterns.Weighted.AxisFlow
