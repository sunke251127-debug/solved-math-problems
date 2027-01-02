import Patterns.AxisFlowSixEdgePrice

/-!
# Combining the binomial and gate bounds

Use the exact ratio of the two adjacent binomial coefficients.
All factors on the left have their original multiplicities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem combine {K H M G I J Q : ℝ}
    (hk : 0 ≤ K) (hh : 0 < H) (hj : 0 < J)
    (hb : 0 ≤ B) (hg : 0 ≤ G) (hi : 0 ≤ I)
    (h0 : J*I = Q*G)
    (h1 : H*X*Y ≤ M*B) (h2 : K*Q*M ≤ D*J*H) :
    K*(X*(I*Y)) ≤ D*B*G := by
  apply le_of_mul_le_mul_left _ (show 0 < J*H by positivity)
  calc
    _ = K*(J*I)*(H*X*Y) := by ring
    _ = K*Q*G*(H*X*Y) := by rw [h0,mul_assoc K Q G]
    _ ≤ K*Q*G*(M*B) := mul_le_mul_of_nonneg_left h1 (by rw [mul_assoc,← h0]; positivity)
    _ = K*Q*M*(B*G) := by ring
    _ ≤ D*J*H*(B*G) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem boundary_apply (hk : 4 ≤ k) (hs : k ≤ s)
    (hd : 1 ≤ d) (hj : j ≤ k+1) (hl : k ≤ 2*(d+j)) (hr : 2*(d+j) ≤ k+2)
    (hu : 1 ≤ u) (hu' : u ≤ 2*d) (ht : t+6 ≤ v+1) :
    ((k:ℝ)+1)*(boxes 6 (s+1) 0 t *
      (((u+j-1).choose j:ℝ)*boxes 6 (s-1) (u-1) (v+2))) ≤
      SlotDelay.charge k j*(d:ℝ)^2*boxes 6 s 1 (t+6)*(((u+j).choose j:ℝ)*boxes 6 s u v) := by
  have hh := bound (hk.trans hs) hu ht
  have h₀ := price hd hk hs hj hl hr hu'
  have hy : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have he := combine (by positivity) (by positivity) (by positivity)
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (choose_down hu j) hh h₀
  linarith only [he]

end SixEdge

end Patterns.Weighted.AxisFlow
