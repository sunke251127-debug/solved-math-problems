import Patterns.BulkTangent

/-!
# Paying for a variable tilt

The quadratic certificate in s = 1/p is independent of the radius.
All decimals in these comparisons are exact rationals.
-/

noncomputable section
namespace Patterns.Density.Barrier

variable {y a s d : ℝ}

theorem square (ha : 0 < a) (hs : 0 < s) (hs' : s ≤ 1/14) :
    2.3535 + 25.4*s - 82*s^2 ≤ 1.7449*a + (0.7939+17.17*s+38*s^2)/a := by
  have ht : (2.3535+25.4*s-82*s^2)^2 ≤ 4*1.7449*(0.7939+17.17*s+38*s^2) := by
    have hi := mul_nonneg (pow_pos hs 3).le (show 0 ≤ 2*25.4 - 82*s by linarith)
    linarith only [hi,hs,sq_nonneg s]
  field_simp
  linarith only [ht,sq_nonneg (2*1.7449*a - (2.3535+25.4*s-82*s^2))]

private lemma round (ha : 0 < a) (hs : 0 < s) :
    1.7449*a + (0.7939+17.17*s+38*s^2)/a + 5.65 + 2.9*s ≤
      0.73696*(7.667 + 2.128*a + 4*s + (2+23.3*s+52*s^2)/a) + 0.17667*a - 0.68/a := by
  field_simp
  linarith only [ha,hs,mul_pos ha hs,sq_nonneg a,sq_nonneg s]

theorem Reserve.cost (hb : Reserve y a s d) (hd : 0 ≤ d) (hy : 1 ≤ y) (ha : 0 < a) (hs : 0 < s)
    (hs' : s ≤ 1/14) :
    8.0035 + 28.3*s - 82*s^2 + 5.89*d ≤ 0.73998*y + 0.17667*a - 0.68/a := by
  linarith only [hd,hb.tangent hd hy ha hs hs',round ha hs,square ha hs hs',hy]

end Patterns.Density.Barrier
