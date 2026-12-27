import Patterns.AxisFlowBranchOrder

/-!
# A bound for the gap and its variation

Subtract the real equation with roots one and
minus the ratio. Two factorizations use that the
smaller root lies in the left half-plane.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem BranchPair.gap (h : BranchPair q Z Y W) : (1+q)/2 ≤ ‖Y-W‖ := by
  have hy := h.sector.trans h.parts.1
  have hr := (le_abs_self (Y-W).re).trans (Complex.abs_re_le_norm _)
  rw [Complex.sub_re] at hr
  linarith only [hr,hy,h.parts.2,mul_le_mul_of_nonneg_left hy h.pos.le]

theorem BranchPair.minus (h : BranchPair q Z Y W) :
    1 ≤ ‖1-W‖ ∧ ‖1+W‖ ≤ ‖1-W‖ := by
  have hy := h.sector.trans h.parts.1
  have hw : W.re ≤ 0 := by linarith only [h.parts.2,
    mul_le_mul_of_nonneg_left hy h.pos.le,h.pos]
  have hr := (le_abs_self ((1:ℂ)-W).re).trans (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,Complex.one_re] at hr
  refine ⟨by linarith only [hr,hw],?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [ellipse_norm,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linarith only [hw]

theorem BranchPair.increase (h : BranchPair q Z Y W) :
    ‖Y-1‖ ≤ (1-q)*‖Z-1‖ ∧ ‖(Y-W)-↑(1+q)‖ ≤ (1-q)*‖Z-1‖ := by
  have ha : (Y-1)*(1-W) = ↑(1-q)*(Z-1) := by
    rw [mul_sub (↑(1-q):ℂ),← h.lin,Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination -h.prod
  have hb : ((Y-W)-↑(1+q))*(1-W)=↑(1-q)*(Z-1)*(1+W) := by
    rw [← ha,Complex.ofReal_add,Complex.ofReal_one]
    linear_combination (W-1)*h.prod
  have he := sub_pos.mpr h.lt
  constructor
  · apply (le_mul_of_one_le_right (norm_nonneg (Y-1)) h.minus.1).trans
    rw [← norm_mul,ha,norm_mul,Complex.norm_of_nonneg he.le]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h.minus.1)
  rw [← norm_mul,hb,norm_mul,norm_mul,Complex.norm_of_nonneg he.le]
  exact mul_le_mul_of_nonneg_left h.minus.2 (by positivity)

end Patterns.Weighted.AxisFlow
