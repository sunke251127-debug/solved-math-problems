import Patterns.AxisFlowPivotGrowth

/-!
# The normalized ratio increases with the order

One can increase the number of bounded parts or shorten the
remaining length at the same time. The factor is independent of
both the width and the length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_raise (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s) (t : ℕ) :
    ((s:ℝ)+1)*scoreRate p (s-1) q t ≤ s*scoreRate p s q t := by
  have he := score_fraction_compare hp hs hq t
  rw [← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)] at he
  rw [scoreRate,scoreRate,Nat.sub_add_cancel hs,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]
  linarith only [he]

theorem score_rate_gain (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s)
    (hw : q ≤ w) (ht : v ≤ t) :
    ((s:ℝ)+1)*scoreRate p (s-1) q t ≤ s*scoreRate p s w v := by
  have he := score_rate_gates hp s q (w-q) t
  rw [Nat.add_sub_of_le hw] at he
  exact (score_rate_raise hp hs hq t).trans (mul_le_mul_of_nonneg_left
    (he.trans (score_rate_falls hp s w ht)) (by positivity))

end Patterns.Weighted.AxisFlow
