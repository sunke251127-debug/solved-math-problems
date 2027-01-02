import Patterns.AxisFlowPivotSixExcess

/-!
# Pay every forward pair at width six

Divide both sides of the coefficient inequality by the
retained factor and use the scaled allowance for the earlier
term of the pair.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

theorem cost (hk : k ≤ s) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    moveCost t 4/multiplier q t ≤ fullCost 6 k s q t (scoreLift s*(1/3)) := by
  have he := scaled_move_cost (by decide : 2 ≤ 6) (by omega) hk (rate hs hq hr t)
  rw [show ((6:ℕ):ℝ)-2=4 by norm_num] at he
  have hp := mult_pos (by exact_mod_cast (show 0 < q by omega) : 0 < (q:ℝ))
    (Nat.cast_nonneg (α:=ℝ) t)
  rw [div_le_iff₀ hp]
  apply he.trans
  rw [fullCost,fullCost]
  exact le_of_eq (by ring)

end SixMoment

theorem PairFrame.six_forward (F : PairFrame 6 k s r w i j)
    (hl : (raisedRaw 6 s n r i a).forward (raisedRaw 6 s n w j a))
    (ht : n=sliceStart 6 s r i a+t) :
    ScoreSlice.Pays k i j (1/3) 0 (raisedRaw 6 s n r i a) (raisedRaw 6 s n w j a) := by
  obtain ⟨hp,hs,_,_,hi⟩ := F.ranges
  have hr := (F.raised_forward_range hl).1
  have hw := F.left_le
  have hk := F.free
  have he := SixMoment.cost hk (F.score.trans hk) (by omega : 1 ≤ r-2*i) (by omega) t
  have hh := head_budget (by decide : 1 ≤ 6) hi
    (mul_nonneg (score_lift_pos hs).le (by norm_num : (0:ℝ) ≤ 1/3)) k s (r-2*i) t
  rw [show r-2*i+i=r-i by omega] at hh
  refine ScoreSlice.of_excess (F.raised a n).2 ?_
    (exact_raised_allowance hp hi (by omega) ht hh)
  exact (F.six_excess hl ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (F.raised_middle hl ht).le)

end Patterns.Weighted.AxisFlow
