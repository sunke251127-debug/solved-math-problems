import Patterns.AxisFlowSpeedMix

/-!
# A strict threshold for the adjacent counts

The count at the shorter length loses at least 21/10
of a width reciprocal. One extra letter is allowed in
the length hypothesis so the estimate applies twice.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem speed_threshold (hp : 1 ≤ p) (hs : 132 ≤ s) (hr : r ≤ s+1)
    (hn : 4*x ≤ 3*(r:ℝ)*p+4) :
    x+21/10*((s:ℝ)/4+(r:ℝ)/10)*p ≤ ((s:ℝ)+(r:ℝ)/2-1/2)*p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hs' : (132:ℝ) ≤ s := by exact_mod_cast hs
  have hr' : (r:ℝ) ≤ s+1 := by exact_mod_cast hr
  have hl : 3/4*(r:ℝ)+1+21/10*((s:ℝ)/4+(r:ℝ)/10) ≤ (s:ℝ)+(r:ℝ)/2-1/2 := by
    linarith only [hs',hr']
  linarith only [hn,hp',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) p)]

theorem speed_le (hp : 1 ≤ p) (hs : 132 ≤ s) (hr : r ≤ s+1)
    (hn : 4*((n:ℝ)-a) ≤ 3*(r:ℝ)*p+4) (hu : 0 ≤ u)
    (h : 0 ≤ budgetAt p n s r a u v + (p:ℝ)/2*u) :
    21/10*u ≤ (p:ℝ)*(u-v) := by
  have hl := mul_le_mul_of_nonneg_right (speed_threshold hp hs hr hn) hu
  have hp' : 0 < p := hp
  have hs' : 0 < s := by omega
  apply le_of_mul_le_mul_left _ (show 0 < ((s:ℝ)/4+(r:ℝ)/10)*p by positivity)
  unfold budgetAt at h
  linarith only [h,hl]

end Patterns.Weighted.AxisFlow
