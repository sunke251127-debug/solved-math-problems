import Patterns.AxisFlowTransportDrop

/-!
# The fourth-power estimate over an arbitrary length gap

Multiply the one-step bound by (t+1)^4. Its left side then forms
a nondecreasing sequence, so no product of variable-length lists
is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_drop (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s+2) (t : ℕ) :
    ((t:ℝ)+1)*scoreRate p s q t ≤ ((t:ℝ)+5)*scoreRate p s q (t+1) := by
  have he := box_ratio_drop hp hs hq t
  rw [box_ratio_eval,box_ratio_eval,prior,prior,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)] at he
  rw [scoreRate,scoreRate,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]
  linarith! only [he]

theorem score_rate_fourth (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s+2) :
    Monotone (fun t : ℕ => ((t:ℝ)+1)^4*scoreRate p s q t) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [Nat.cast_succ]
  have hh : ((t:ℝ)+1)^3*(t+5) ≤ ((t:ℝ)+1+1)^4 := by
    rw [← sub_nonneg]
    ring_nf
    positivity
  have he := mul_le_mul_of_nonneg_left (score_rate_drop hp hs hq t)
    (show 0 ≤ ((t:ℝ)+1)^3 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hh (score_rate_pos hp s q (t+1)).le]

theorem score_rate_close (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s+2) (ht : t ≤ v) (d : ℕ) :
    scoreRate p s q t ≤ (((v:ℝ)+1)/(t+1:ℝ))^4*scoreRate p s (q+d) v := by
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact (score_rate_fourth hp hs hq ht).trans
    (mul_le_mul_of_nonneg_left (score_rate_gates hp s q d v) (by positivity))

end Patterns.Weighted.AxisFlow
