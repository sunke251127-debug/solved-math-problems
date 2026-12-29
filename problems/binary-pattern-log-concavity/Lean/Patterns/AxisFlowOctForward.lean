import Patterns.AxisFlowOctExcess

/-!
# Pay the forward product at slope four over twenty-seven

The bound applies to every supported forward pair,
with no upper bound on either score or length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem forward (F : PairFrame p k s r w i j)
    (h₈ : 8 ≤ p) (h₉ : p ≤ 9)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    ScoreSlice.Pays k i j (4/27) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨hp,hs,_,_,hi⟩ := F.ranges
  have hr := (F.raised_forward_range hl).1
  have hw := F.left_le
  have hk := F.free
  have he := cost h₈ h₉ hk (F.score.trans hk) (by omega : 1 ≤ r-2*i) (by omega) t
  have hh := head_budget (by omega : 1 ≤ p) hi
    (mul_nonneg (score_lift_pos hs).le (by norm_num : (0:ℝ) ≤ 4/27)) k s (r-2*i) t
  rw [show r-2*i+i=r-i by omega] at hh
  refine ScoreSlice.of_excess (F.raised a n).2 ?_
    (exact_raised_allowance hp hi (by omega) ht hh)
  exact (excess F h₈ h₉ hl ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (F.raised_middle hl ht).le)

end EightNine

end Patterns.Weighted.AxisFlow
