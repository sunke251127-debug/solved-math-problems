import Patterns.AxisFlowPivotSlope
import Patterns.AxisFlowUlcMoment
import Patterns.AxisFlowTransportFourFactors
import Patterns.AxisFlowTransportShortEdge

/-!
# Six terms suffice at the contact point

Truncate the binomial expansion after the fifth power.
After clearing denominators, translation by five leaves
only nonnegative coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem first_six (hm : 5 ≤ m) (hx : 0 ≤ x) :
    (∑ i ∈ range 6, x^i*(m.choose i:ℝ)) ≤ (x+1)^m := by
  rw [add_pow]
  simp only [one_pow,mul_one]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun i _ _ => by positivity)

set_option maxHeartbeats 900000 in
theorem intercept (hm : 5 ≤ m) :
    7*(m:ℝ)^2+16*m+8 ≤ ((m:ℝ)+2)^2*(2/(m:ℝ)+1)^m := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (first_six hm (by positivity : 0 ≤ 2/(m:ℝ))) (sq_nonneg _))
  simp only [sum_range_succ,sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right,
    hit_quadratic,hit_cubic,hit_quartic,hit_quintic,Nat.cast_one]
  field_simp
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ (m:ℝ)=5+u :=
    ⟨(m:ℝ)-5,sub_nonneg.mpr (by exact_mod_cast hm),by ring⟩
  rw [he,← sub_nonneg]
  ring_nf
  positivity

end WindowSlope

end Patterns.Weighted.AxisFlow
