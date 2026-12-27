import Patterns.AxisFlowFourCompare

/-!
# The product estimate when the left side has more dimers

The common part costs one. The tail uses at most
0.72 p⁴ while the other side contains at least
0.037 p⁴, giving a total cost below 20.5.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p s r q w t v : ℕ}

theorem four_cost (hp : 55 ≤ p) (q : ℕ)
    (hs : 25*(r+w) ≤ 51*s) (hv : 51*t+26*(p-4) ≤ 25*v)
    (ht : 25*(v+r+1) ≤ 18*p*(r+1)) :
    boxes p s q t * boxes p (r+1) (w+3) (v+(p-4)) ≤
    41/2*(boxes p (s+1) (q+3) (t+(p-4))*boxes p r w v) := by
  have ha := boxes_nn p s q t
  have hb := boxes_nn p r w v
  have hc := boxes_nn p (s+1) (q+3) (t+(p-4))
  have hm := four_gain p s q t (show p-4+0 ≤ p-4 by omega)
  have hl := le_trans (mul_le_mul_of_nonneg_right (four_near hp) ha) hm
  have hu := mul_le_mul_of_nonneg_right (four_tail p r w v (p-4)) ha
  have he := four_common (by omega : 1 ≤ p) q hs hv
  have hr := mul_le_mul_of_nonneg_right (four_reserve p r w v ht) ha
  linarith! only [hu,he,hr,mul_le_mul_of_nonneg_right hl hb,mul_nonneg hc hb]

end Patterns.Weighted.AxisFlow
