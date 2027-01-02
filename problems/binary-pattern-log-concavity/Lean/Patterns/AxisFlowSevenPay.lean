import Patterns.AxisFlowSevenAdvance

/-!
# The forward inequality at width seven

The factor four in the arithmetic mean estimate combines
with the coefficient sixteen in the cost. This gives the
required slope of four twenty-sevenths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem allowance (hs : 1 ≤ s) (hk : k ≤ s)
    (he : Cost s q t d Y) :
    (Y-1)^2 ≤ ((d:ℝ)^2*(scoreLift s*(4/27)*prevRate 7 s q t/(((k:ℝ)+1)*(q+1))))*Y := by
  have hh : 4*((k:ℝ)+1)*(q+1) ≤ scoreLift s*((s:ℝ)+q+1)^2 := by
    have h₁ : (k:ℝ)+1 ≤ scoreLift s*s := by
      rw [score_lift_mul hs]
      linarith only [show (k:ℝ) ≤ s by exact_mod_cast hk]
    have h₂ : 4*(s:ℝ)*(q+1) ≤ ((s:ℝ)+q+1)^2 := by
      linarith only [sq_nonneg ((s:ℝ)-(q+1))]
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (q:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left h₂ (score_lift_pos hs).le]
  unfold Cost at he
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (score_lift_pos hs).le,
    mul_le_mul_of_nonneg_right hh (sq_nonneg (Y-1))]

theorem forward (F : PairFrame 7 k s r w i j)
    (hl : (raisedRaw 7 s n r i a).forward (raisedRaw 7 s n w j a))
    (ht : n=sliceStart 7 s r i a+t) :
    ScoreSlice.Pays k i j (4/27) 0 (raisedRaw 7 s n r i a) (raisedRaw 7 s n w j a) := by
  obtain ⟨hp,hs,_,_,hi⟩ := F.ranges
  have hr := (F.raised_forward_range hl).1
  have hw := F.left_le
  have hk := F.free
  have hj := F.lt
  have he := costs (F.score.trans hk) (by omega : 1 ≤ r-2*i)
    (by omega) (by omega : 1 ≤ i-j) t
  have hh := head_budget (by decide : 1 ≤ 7) hi
    (mul_nonneg (score_lift_pos hs).le (by norm_num : (0:ℝ) ≤ 4/27)) k s (r-2*i) t
  rw [show r-2*i+i=r-i by omega] at hh
  obtain ⟨hS,hT⟩ := F.raised a n
  refine ScoreSlice.of_excess hT ?_ (exact_raised_allowance hp hi (by omega) ht hh)
  rw [← Nat.cast_sub hj.le]
  exact hS.direct_lower hT (F.raised_middle hl ht) hl (advance F hl ht) (allowance hs hk he)

theorem ahead : SlotDelay.Ahead 7 := by
  intro k s r w i j n a t F hl hn
  obtain ⟨hs,ht⟩ := F.raised a n
  exact SlotDelay.raise_price hs ht (forward F hl hn)

end Seven

end Patterns.Weighted.AxisFlow
