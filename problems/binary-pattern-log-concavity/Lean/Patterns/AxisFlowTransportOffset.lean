import Patterns.AxisFlowTransportOneGate

/-!
# Changing the comparison length by at most one on the short side

If T ≤ v+1 the same upper estimate holds with denominator T² and
numerator p(s+1)+T. The other length need not be bounded above.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ceiling_move (ha : 0 ≤ A) (hy : 0 ≤ y) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hh : U ≤ V+1) (he : (V+1)*(V+2)*x ≤ (A+V)*y) :
    U^2*x ≤ (A+U)*y := by
  have h1 := mul_le_mul hh (show U ≤ V+2 by linarith) hu (by positivity)
  have h2 := mul_le_mul hh (show V ≤ V+2 by linarith) hv (by positivity)
  have h3 : U^2*(A+V) ≤ (V+1)*(V+2)*(A+U) := by
    linarith only [mul_le_mul_of_nonneg_right h1 ha,mul_le_mul_of_nonneg_right h2 hu]
  apply le_of_mul_le_mul_left _ (show 0 < (V+1)*(V+2) by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg U),mul_le_mul_of_nonneg_right h3 hy]

theorem ceiling_at (hp : 1 ≤ p) (hs : 1 ≤ s) (hu : 1 ≤ u) (ht : t ≤ v+1) :
    (p:ℝ)*(s+1)*(t:ℝ)^2*boxes p (s-1) (u-1) (v+2) ≤
      ((s:ℝ)+u)^2*((p:ℝ)*(s+1)+t)*boxes p s u v := by
  have he := shifted_ceiling hp hs hu v
  have hx := boxes_nn p s u v
  have hm : (t:ℝ) ≤ v+1 := by exact_mod_cast ht
  have hh : ((v:ℝ)+1)*(v+2)*((p:ℝ)*(s+1)*boxes p (s-1) (u-1) (v+2)) ≤
      ((p:ℝ)*(s+1)+v)*(((s:ℝ)+u)^2*boxes p s u v) := by linarith only [he]
  linarith only [ceiling_move (by positivity) (by positivity) (by positivity)
    (by positivity) hm hh]

end Patterns.Weighted.AxisFlow
