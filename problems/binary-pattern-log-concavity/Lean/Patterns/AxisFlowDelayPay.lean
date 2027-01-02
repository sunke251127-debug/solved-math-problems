import Patterns.AxisFlowDelaySlots

/-!
# All interior reverse pairs from width seven

Combine the previous-hit lower bound with the available
slot ratio. The estimate applies wherever the middle entry
with the larger hit count has positive support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

set_option maxHeartbeats 1300000 in
theorem budget (hp : 7 ≤ p) (hs : 4 ≤ s) (hu : s ≤ k+1) (hj : j ≤ k+1)
    (he : ((q:ℝ)+2)*((k:ℝ)+2-j)*(4*((k:ℝ)+1)+(q+1:ℝ)+d)^2 ≤
      26*((k:ℝ)+2)^2*((m:ℝ)+1)*(q+1+2*d)) (t : ℕ) :
    ScoreBudget p k s q m t (scoreLift s*charge k j) 0 (cost k q d) := by
  have hx : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  have hy : 0 < (k:ℝ)+2-j := by linarith
  have hl := mul_le_mul (price_lift (by omega : 1 ≤ s) hu) (factor_lower hp hs hj q t)
    (by positivity) (mul_nonneg (score_lift_pos (by omega)).le (by positivity))
  rw [ScoreBudget,cost_product,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hy
  linarith only [he,mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 4*((m:ℝ)+1)*(q+1+2*d) by positivity)]

theorem reverse (F : PairFrame p k s r w i j) (hp : 7 ≤ p) (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a)) :
    ScoreSlice.Pays k i j (charge k j) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.raised_reverse_range hl).2.1
  have hh : n=sliceStart p s r i a+(t+2) := by omega
  have hi := F.ranges.2.2.2.2
  have hu := F.left_le
  have hj := F.lt
  exact ScoreSlice.of_excess (F.raised a n).2 (excess F (by omega) hr hl hh)
    (exact_raised_allowance (by omega) hi hr hh
      (budget hp (F.score.trans F.free) F.free_le (by omega : j ≤ k+1)
        (price_slots F hr rfl rfl rfl) _))

end SlotDelay

end Patterns.Weighted.AxisFlow
