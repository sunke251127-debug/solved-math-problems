import Patterns.AxisFlowPivotExact
import Patterns.AxisFlowTransportDirectLength
import Patterns.AxisFlowPivotMomentRate

/-!
# The score factor cancels one free slot

With the preceding coefficient scaled by (s+1)/s, the sufficient
lower bound involves s(q+1). The inequality k ≤ s is enough.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem exact_length_budget (hp : 5 ≤ p) (hs : 1 ≤ s) (ha : 0 ≤ A)
    (hk : k ≤ s) (hi : 1 ≤ i)
    (he : 16*((p:ℝ)-2)^2*s*(q+1) ≤ ((t:ℝ)+1)^2*(A*prevRate p s q t)) :
    ScoreBudget p k s q (q+i) t (scoreLift s*A) 0 (16*((p:ℝ)-2)^2/((t:ℝ)+1)^2) := by
  have hb := score_lift_pos hs
  apply budget_by_length hp (mul_nonneg hb.le ha) hi
  have hl : (k:ℝ)+1 ≤ scoreLift s*s := by
    rw [score_lift_mul hs]
    exact_mod_cast Nat.succ_le_succ hk
  linarith only [mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 16*((p:ℝ)-2)^2*(q+1) by positivity)]

theorem WideMoment.forward (hp : 18 ≤ p) (hs : 4 ≤ s) (hk : k ≤ s)
    (hi : 1 ≤ i) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    ScoreBudget p k s q (q+i) t (scoreLift s*(1/3)) 0 (16*((p:ℝ)-2)^2/((t:ℝ)+1)^2) := by
  apply exact_length_budget (by omega) (by omega) (by norm_num) hk hi
  linarith only [WideMoment.rate_lower hp hs hq hr t]

end Patterns.Weighted.AxisFlow
