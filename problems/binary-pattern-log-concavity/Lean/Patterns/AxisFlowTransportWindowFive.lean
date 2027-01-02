import Patterns.AxisFlowTransportWindowGeom

/-!
# The geometric estimate at width 5

Split at 61/100. Translation handles the upper interval and
a reciprocal substitution handles the lower one. Both give
polynomials with nonnegative coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 1000000 in
theorem window_five (hx : 0 ≤ x) :
    60*(1-x)*x^3 ≤ 13/10*windowGeometric 4 x := by
  rcases le_or_gt (61/100:ℝ) x with he|he
  · obtain ⟨u,hu,hr⟩ : ∃ u : ℝ, 0 ≤ u ∧ x=61/100+u :=
      ⟨x-61/100,by linarith,by ring⟩
    rw [hr]
    norm_num [windowGeometric,Finset.sum_range_succ]
    rw [← sub_nonneg]
    ring_nf
    positivity
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    norm_num [windowGeometric,Finset.sum_range_succ]
  obtain ⟨u,hu,hr⟩ : ∃ u : ℝ, 0 ≤ u ∧ x=(61/100)/(1+u) := by
    have hu : 0 ≤ (61/100-x)/x := div_nonneg (sub_nonneg.mpr he.le) h.le
    refine ⟨(61/100-x)/x,hu,(eq_div_iff (by positivity)).mpr ?_⟩
    field_simp <;> ring
  rw [hr]
  norm_num [windowGeometric,Finset.sum_range_succ]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
