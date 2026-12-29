import Patterns.AxisFlowTransportFraction

/-!
# The telescoping bound for additional free coordinates

One extra free coordinate increases the score ratio by at most
(s+3)/(s+1). The intermediate factors cancel in the product over
any number of added coordinates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_step (hp : 1 ≤ p) (s q t : ℕ) :
    ((s:ℝ)+1)*scoreRate p (s+1) q t ≤ ((s:ℝ)+3)*scoreRate p s q t := by
  rw [scoreRate,scoreRate,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]
  have he := box_advance hp (show 1 ≤ s+1 by omega) q t
  rw [Nat.cast_succ] at he
  have hh := mul_le_mul_of_nonneg_right he
    (mul_nonneg (boxes_nn p (s+1) q (t+2)) (boxes_nn p (s+2) (q+1) t))
  have hl := congrArg (fun x : ℝ => ((s:ℝ)+1)*boxes p (s+1) q (t+2)*x)
    (box_loss_mul hp (s+1) (q+1) t)
  have hr := congrArg (fun x : ℝ => ((s:ℝ)+3)*boxes p (s+2) (q+1) t*x)
    (box_loss_mul hp s q (t+2))
  linarith! only [hh,hl,hr]

theorem score_rate_iterate (hp : 1 ≤ p) (s q t d : ℕ) :
    ((s:ℝ)+1)*(s+2)*scoreRate p (s+d) q t ≤
      ((s:ℝ)+d+1)*((s:ℝ)+d+2)*scoreRate p s q t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := score_rate_step hp (s+d) q t
    rw [Nat.cast_add] at he
    rw [Nat.cast_succ,show s+d.succ=s+d+1 by omega]
    apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+d+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ (s:ℝ)+d+3 by positivity),
      mul_le_mul_of_nonneg_left he (show 0 ≤ ((s:ℝ)+1)*(s+2) by positivity)]

theorem score_rate_move (hp : 1 ≤ p) (ht : t ≤ v) (s q d : ℕ) :
    ((s:ℝ)+1)*(s+2)*scoreRate p s (q+d) v ≤
      ((s:ℝ)+d+1)*((s:ℝ)+d+2)*scoreRate p s q t := by
  apply le_trans _ (score_rate_iterate hp s q t d)
  exact mul_le_mul_of_nonneg_left
    ((score_rate_falls hp s (q+d) ht).trans (score_rate_free hp s q d t)) (by positivity)

end Patterns.Weighted.AxisFlow
