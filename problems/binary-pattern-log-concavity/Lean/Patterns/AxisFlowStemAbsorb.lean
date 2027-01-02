import Patterns.AxisFlowStemReserve

/-!
# Using a lower bound on the central term

The ratio of the two adjacent binomial coefficients
converts their product to a square. The cleared comparison
bounds the resulting loss by the diagonal allowance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {z x y k s t A B M L D H U X Y : ℝ}

namespace Stem

theorem absorb (hk : 0 ≤ k) (hs : 0 ≤ s) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hu : 0 < U) (hy : 0 < Y) (hL : 0 ≤ L) (hD : 0 < D)
    (hx : (t+1)*X=(s+t+1)*Y) (hb : U*L*Y ≤ D*B)
    (hf : -z*U^2*(X*Y) ≤ B^2-M) (hp : 0 ≤ test k s t z 1 L D) :
    (k+1)*s*t*(M-B^2) < reserve k s t z*B^2 := by
  have hr := reserve_bound hz hp
  have hn : 0 ≤ reserve k s t z := by
    have hh := lt_of_le_of_lt (by positivity : 0 ≤ (k+1)*s*t*z*(s+t+1)*D^2) hr
    rw [mul_assoc (reserve k s t z)] at hh
    exact (pos_of_mul_pos_left hh (by positivity)).le
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (t+1)*D^2 by positivity)
  calc
    _ ≤ (k+1)*s*t*(z*U^2*(X*Y))*((t+1)*D^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith only [hf]) (by positivity)
    _ = (k+1)*s*t*z*(s+t+1)*D^2*(U*Y)^2 := by
      linear_combination (k+1)*s*t*z*U^2*Y*D^2 * hx
    _ < reserve k s t z*(t+1)*L^2*(U*Y)^2 :=
      mul_lt_mul_of_pos_right hr (by positivity)
    _ = reserve k s t z*(t+1)*(U*L*Y)^2 := by ring
    _ ≤ reserve k s t z*(t+1)*(D*B)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) (by positivity)
    _ = _ := by ring

end Stem

end Patterns.Weighted.AxisFlow
