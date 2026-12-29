import Patterns.AxisFlowPivotExactForward
import Patterns.AxisFlowPivotReverse
import Patterns.AxisFlowTransportReverseAll
import Patterns.AxisFlowTransportShiftFloor

/-!
# Using the slot difference in the reverse direction

Instead of halving the free order, keep the inequality
2(m+1) ≥ k+1+q. The remaining score factor handles all
orders down to four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem WideMoment.reverse_slots (hk : 4 ≤ k) (hs : k ≤ s) (hu : s ≤ k+1)
    (hq : q+1 ≤ k) (hm : k+1+q ≤ 2*(m+1)) :
    9*((k:ℝ)+1)+75*(q+2) ≤ 90*scoreLift s*(m+1) := by
  have ha : 4 ≤ (s:ℝ) := by exact_mod_cast (hk.trans hs)
  have hb : 5 ≤ (k:ℝ)+1 := by exact_mod_cast (show 5 ≤ k+1 by omega)
  have hc : (s:ℝ) ≤ k+1 := by exact_mod_cast hu
  have hd : (q:ℝ)+2 ≤ k+1 := by exact_mod_cast (show q+2 ≤ k+1 by omega)
  have he : (k:ℝ)+1+q ≤ 2*((m:ℝ)+1) := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s by linarith)
  rw [show 90*scoreLift s*((m:ℝ)+1)*s=90*(scoreLift s*s)*(m+1) by ring,
    score_lift_mul (by omega)]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (s:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 30*(s:ℝ)-45 by linarith),
    hc,mul_le_mul ha hb (by norm_num) (by positivity)]

theorem WideMoment.reverse_budget (hp : 18 ≤ p) (hk : 4 ≤ k) (hs : k ≤ s) (hu : s ≤ k+1)
    (hq : q+1 ≤ k) (hm : k+1+q ≤ 2*(m+1)) (t : ℕ) :
    ScoreBudget p k s q m t (scoreLift s*(1/3)) 0 (reverseCost k q) := by
  have hl := score_lift_pos (by omega : 1 ≤ s)
  have hv : 270 ≤ prevRate p s q t := by
    apply le_trans _ (shift_previous (by omega) (hk.trans hs) q t)
    have hx : 18 ≤ (p:ℝ) := by exact_mod_cast hp
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2]
  rw [ScoreBudget,reverse_cost_mul]
  linarith only [mul_le_mul_of_nonneg_right (reverse_slots hk hs hu hq hm)
      (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ scoreLift s*((k:ℝ)+1)*(m+1) by positivity)]

end Patterns.Weighted.AxisFlow
