import Patterns.AxisFlowRowConvolution

/-!
# The product rule for the two-index inequality

Each factor contributes one copy of the inequality,
convolved with the other factor. The product rule for
the length moment gives precisely the combined margin.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem transported (ht : Condition s F) (hg : Kernel G) (hij : i ≤ j) :
    0 ≤ margin s (F ⊛ G) (unitPart ⊛ F ⊛ G) (lag (F ⊛ G)) (moment F ⊛ G)
      (lag (moment F ⊛ G)) i j := by
  have ha : 0 ≤ ∑ a ∈ range (j+1), ∑ b ∈ range (j+1), test s F a b*weight G i j a b :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => test_mul ht hg hij _ _
  simp only [test,margin,sub_mul,mul_assoc (2*(s:ℝ)),sum_sub_distrib,← mul_sum] at ha
  rw [wedge_sum _ _ hg hij,wedge_sum _ _ hg hij,wedge_sum _ _ hg hij] at ha
  unfold margin lag
  unfold lag at ha
  simp only [Length.assoc] at ha
  linarith only [ha]

theorem Condition.product (hf : Kernel F) (hg : Kernel G) (ht : Condition s F)
    (hu : Condition t G) : Condition (s+t) (F ⊛ G) := by
  intro i j hij
  have ha := transported ht hg hij
  have hb := transported hu hf hij
  rw [Length.comm G F,Length.comm (moment G) F] at hb
  rw [test,moment_product]
  simp only [margin,wedge,lag,Length.add_right,Pi.add_apply,Nat.cast_add] at ha hb ⊢
  linarith only [ha,hb]

end RowNewton

end Patterns.Weighted.AxisFlow
