import Patterns.AxisFlowDelaySingle

/-!
# The reverse comparison at the last possible hit

The shorter bound for adjacent counts and the estimate
for larger distances give the same coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem last_budget (hk : k+1 ≤ 2*i+1) (hd : i=j+d) (hu : u ≤ 2*d)
    (hd' : 1 ≤ d) (hs : 4 ≤ s) (hw : u ≤ s+1) (hl : k ≤ s) :
    ((k:ℝ)+1)*u*(2*((s:ℝ)+u)^2) ≤
      (32/3)*(d:ℝ)^2*((j:ℝ)+u)*(s+1:ℝ)^2 := by
  rcases hd'.eq_or_lt with h|h
  · subst d
    simpa using adjacent hk hd (by omega : u ≤ 2) hs hl
  have hh := mul_le_mul (reverse_slots hk hd hu hd') (several hs h hu hw)
    (by positivity) (by positivity)
  linarith only [hh]

theorem combine {P K H M G I J Q : ℝ}
    (hp : 0 < P) (hk : 0 ≤ K) (hh : 0 < H) (hj : 0 < J)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hg : 0 ≤ G) (hi : 0 ≤ I)
    (h0 : J*I = Q*G)
    (h1 : P*H*X*Y ≤ M*B) (h2 : K*Q*M ≤ (32/3)*D*J*H) (h3 : 32/3 ≤ A*P) :
    K*(X*(I*Y)) ≤ A*D*B*G := by
  apply le_of_mul_le_mul_left _ (show 0 < J*P*H by positivity)
  calc
    _ = K*(J*I)*(P*H*X*Y) := by ring
    _ = K*Q*G*(P*H*X*Y) := by rw [h0,mul_assoc K Q G]
    _ ≤ K*Q*G*(M*B) := mul_le_mul_of_nonneg_left h1 (by rw [mul_assoc,← h0]; positivity)
    _ = K*Q*M*(B*G) := by ring
    _ ≤ (32/3)*D*J*H*(B*G) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ D*J*H*B*G by positivity)]

end SlotDelay

end Patterns.Weighted.AxisFlow
