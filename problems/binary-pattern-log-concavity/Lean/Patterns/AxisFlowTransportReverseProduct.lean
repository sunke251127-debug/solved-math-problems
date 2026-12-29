import Patterns.AxisFlowTransportReverseScale

/-!
# Combining the reverse support estimates

The free and bounded components, the two slot multiplicities and
the coefficient rate are combined after clearing positive factors.
No denominator is a count of a possibly empty support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem reverse_product_real {P K H M G I J Q : ℝ}
    (hp : 0 < P) (hk : 0 ≤ K) (hh : 0 < H) (hj : 0 < J)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hg : 0 ≤ G) (hi : 0 ≤ I)
    (h0 : J*I = Q*G)
    (h1 : P*H*X*Y ≤ M*B) (h2 : K*Q*M ≤ 12*D*J*H) (h3 : 12 ≤ A*P) :
    K*(X*(I*Y)) ≤ A*D*B*G := by
  apply le_of_mul_le_mul_left _ (show 0 < J*P*H by positivity)
  calc
    _ = K*(J*I)*(P*H*X*Y) := by ring
    _ = K*Q*G*(P*H*X*Y) := by rw [h0,mul_assoc K Q G]
    _ ≤ K*Q*G*(M*B) := mul_le_mul_of_nonneg_left h1 (by rw [mul_assoc,← h0]; positivity)
    _ = K*Q*M*(B*G) := by ring
    _ ≤ 12*D*J*H*(B*G) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ D*J*H*B*G by positivity)]

end Patterns.Weighted.AxisFlow
