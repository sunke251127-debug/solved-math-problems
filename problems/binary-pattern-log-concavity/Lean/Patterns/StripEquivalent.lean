import Patterns.StripWords

/-! The unscaled polynomial residual is equivalent to each
of the two strict quantitative inequalities, with no loss in either direction. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer Strip

variable (w : Family)

private theorem algebra {a b c x y z s : ℝ} (hb : 0 < b) (hy : 0 < y) :
    (y^2*(s+1)*(a*c) < s*x*z*b^2) ↔
    1+s*(y^2-x*z)/y^2 < (s+1)*(1-a*c/b^2) := by
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem strict_iff (useDegree : Bool) (n k : ℕ) (hk : 1 ≤ k) (hx : 0 < w.words n k) :
    w.StrictAt n k ↔ column w.model (w.correction useDegree) k < w.gap useDegree n k := by
  rw [StrictAt,algebra hx (mass_pos _ _),Nat.cast_add]
  unfold column gamma gap correction scale
  rw [det_eq w.model k hk]
  cases useDegree
  · simp only [Bool.false_eq_true,if_false]
    have hh : (0:ℝ) < ((k:ℝ)+1)/((k:ℝ)+1+w.model.degreeShift) := by positivity
    rw [← mul_lt_mul_iff_right₀ hh,← mul_assoc, show (k:ℝ)+w.model.degreeShift+1 =
      (k:ℝ)+1+w.model.degreeShift by ring,div_mul_cancel₀ _ (by positivity)]
  · simp [div_self (show (k:ℝ)+1 ≠ 0 by positivity)]

end Patterns.Weighted.Family
