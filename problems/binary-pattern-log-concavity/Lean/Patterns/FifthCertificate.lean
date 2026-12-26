import Patterns.FifthRoot
import Patterns.FifthWords

/-!
# A polynomial certificate at the fifth score

In the cleared comparison the coefficient of x^12 cancels. The coefficient
of x^11 has exactly the sign of the first correction. The remainder is
strictly positive even when that coefficient vanishes. In the five highest
rows of the remainder, u = 35 − z absorbs a negative coefficient of z^9.
-/

noncomputable section
namespace Patterns.Weighted.Fifth

def mass5 (z : ℝ) : ℝ := 6*z^2 + 32*z + 32

private def rest (x z u : ℝ) : ℝ :=
    2073600*(36*z^9 + 1416*z^8 + 18280*z^7 + 101724*z^6 + 297081*z^5 + 497476*z^4 + 489344*z^3 +
      274816*z^2 + 79872*z + 9216) +
    69120*x*(3042*z^9 + 132138*z^8 + 1780617*z^7 + 10197368*z^6 + 30584899*z^5 + 52638823*z^4 +
      53280576*z^3 + 30805152*z^2 + 9202944*z + 1085184) +
    384*x^2*(637821*z^9 + 32332482*z^8 + 461386023*z^7 + 2737823817*z^6 + 8479151737*z^5 +
      15091405979*z^4 + 15857016832*z^3 + 9576227616*z^2 + 3019150080*z + 382059264) +
    32*x^3*(4770954*z^9 + 305647938*z^8 + 4681994430*z^7 + 28957611543*z^6 + 92981644670*z^5 +
      171573985024*z^4 + 187012034880*z^3 + 117076758272*z^2 + 38137355776*z + 4948697088) +
    40*x^4*(1332261*z^9 + 124362054*z^8 + 2072670492*z^7 + 13441826718*z^6 + 44993393168*z^5 +
      86646662272*z^4 + 98869182208*z^3 + 65058891264*z^2 + 22392711168*z + 3085451264) +
    20*x^5*(431379*z^9 + 85783428*z^8 + 1578339804*z^7 + 10799879112*z^6 + 37889465840*z^5 +
      76567872256*z^4 + 91945412096*z^3 + 63902132224*z^2 + 23351128064*z + 3438936064) +
    6*x^6*((64344249 + 106623*u)*z^8 + 1406882736*z^7 + 10228574184*z^6 + 37845758624*z^5 +
      80741651968*z^4 + 102577419264*z^3 + 75590715392*z^2 + 29378191360*z + 4614586368) +
    9*x^7*((4965687 + 69939*u)*z^8 + 175966320*z^7 + 1370166592*z^6 + 5384865280*z^5 +
      12221863936*z^4 + 16569528320*z^3 + 13080281088*z^2 + 5474811904*z + 930086912) +
    60*x^8*((38529 + 2349*u)*z^8 + 3396192*z^7 + 28563168*z^6 + 120070848*z^5 + 292123392*z^4 +
      426574848*z^3 + 365133824*z^2 + 167231488*z + 31391744) +
    10*x^9*((1392933 + 8937*u + 1647*u*z)*z^7 + 15632160*z^6 + 70686272*z^5 + 185316352*z^4 +
      293246976*z^3 + 274178048*z^2 + 138625024*z + 29097984) +
    2*x^10*((91641 + 9261*u + 513*u*z)*z^7 + 4191984*z^6 + 20469824*z^5 + 57948928*z^4 +
      99518464*z^3 + 101732352*z^2 + 56770560*z + 13303808)

set_option maxHeartbeats 1600000 in
private theorem rest_pos {x z u : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    0 < rest x z u := by
  unfold rest
  positivity

set_option maxHeartbeats 9000000 in
private theorem identity (x z : ℝ) :
    (mass5 z ^ 2 + z^5) * center x z ^ 2 - mass5 z ^ 2 * left x z * right x z =
      4 * (rest x z (35-z) - (z+4)*(3*z+4)*septic z*x^11) := by
  unfold mass5 center left right rest septic
  ring

theorem certificate {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hh : septic z ≤ 0) :
    mass5 z ^ 2 * left x z * right x z < (mass5 z ^ 2 + z^5) * center x z ^ 2 := by
  rw [← sub_pos, identity]
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (z+4)*(3*z+4) by positivity) hh)
    (show 0 ≤ x^11 by positivity)
  exact mul_pos (by norm_num) (sub_pos.mpr (hn.trans_lt (rest_pos hx hz
    (sub_nonneg.mpr (upper hz hh)))))

end Patterns.Weighted.Fifth
