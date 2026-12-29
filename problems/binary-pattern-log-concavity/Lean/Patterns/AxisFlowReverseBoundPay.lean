import Patterns.AxisFlowReverseBoundSlots

/-!
# The reverse interior comparison from width six

The global lower bound on the previous-hit rate is thirty
at width six. Together with the placement estimate this
leaves the factor 25/24 available for the variance estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace ReverseBound

theorem factor_lower (hp : 6 ≤ p) (hs : 4 ≤ s) (hj : j ≤ k+1) (q t : ℕ) :
    40/9*((k:ℝ)+2) ≤ SlotDelay.charge k j*((k:ℝ)+2-j)*prevRate p s q t := by
  rw [SlotDelay.charge_eq hj]
  have hx : 6 ≤ (p:ℝ) := by exact_mod_cast hp
  have hh : 40/9 ≤ 4/27*prevRate p s q t := by
    linarith only [shift_previous (by omega : 5 ≤ p) hs q t,
      pow_le_pow_left₀ (by norm_num) hx 2]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ)+2 by positivity)]

set_option maxHeartbeats 1300000 in
theorem budget (hp : 6 ≤ p) (hs : 4 ≤ s) (hu : s ≤ k+1) (hj : j ≤ k+1)
    (he : 15*((q:ℝ)+2)*((k:ℝ)+2-j)*((k:ℝ)+1)^2 ≤
      16*((k:ℝ)+2)^2*((m:ℝ)+1)*(q+1+2*d)) (t : ℕ) :
    ScoreBudget p k s q m t (scoreLift s*SlotDelay.charge k j) 0 (25/24*cost q d) := by
  have hx : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  have hy : 0 < (k:ℝ)+2-j := by linarith
  have hl := mul_le_mul (SlotDelay.price_lift (by omega : 1 ≤ s) hu) (factor_lower hp hs hj q t)
    (by positivity) (mul_nonneg (score_lift_pos (by omega)).le (by positivity))
  rw [ScoreBudget,cost,zero_mul,zero_mul,add_zero,← mul_div_assoc (25/24:ℝ),← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hy
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (q:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((m:ℝ)+1)*(q+1+2*d)*((q:ℝ)+1) by positivity)]

theorem reverse (F : PairFrame p k s r w i j) (hp : 6 ≤ p) (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a)) :
    ScoreSlice.Pays k i j (SlotDelay.charge k j) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.raised_reverse_range hl).2.1
  have hh : n=sliceStart p s r i a+(t+2) := by omega
  have hi := F.ranges.2.2.2.2
  have hu := F.left_le
  have hj := F.lt
  refine ScoreSlice.of_excess (F.raised a n).2 ?_
    (exact_raised_allowance (by omega) hi hr hh
      (budget hp (F.score.trans F.free) F.free_le (by omega : j ≤ k+1)
        (price F hr rfl rfl rfl) _))
  obtain ⟨hS,hT⟩ := F.raised a n
  apply (excess F (by omega) hr hl hh).trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hS.center hT.center)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact le_mul_of_one_le_left (by unfold cost; positivity) (by norm_num)

end ReverseBound

end Patterns.Weighted.AxisFlow
