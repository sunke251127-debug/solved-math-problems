import Patterns.AxisFlowTrioWeights

/-!
# The previous-hit fraction from width ten

The fourth term needs the nonnegative tail at every step,
including lengths for which a single derivative bound is negative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length SevenMoment

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Trio

def tailPoly (X Y : ℝ) := 13/4*(Y+3)+63/16*lastWeight X Y
def innerPoly (X Y : ℝ) := 15/8*(Y+2)*(Y+3)+nextWeight X Y*tailPoly X Y
def poly (X Y : ℝ) :=
  1/2*(Y+1)*(Y+2)*(Y+3)+firstWeight X Y*innerPoly X Y

theorem tail_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ tailPoly X Y := by
  unfold tailPoly lastWeight
  linarith only [hx,hy]

theorem core_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ innerPoly X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he,innerPoly,nextWeight,tailPoly,lastWeight]
  ring_nf
  positivity

theorem combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (ha : firstWeight X Y*A ≤ (Y+1)*B)
    (hb : nextWeight X Y*B ≤ (Y+2)*C)
    (hc : lastWeight X Y*C ≤ (Y+3)*D) :
    poly X Y*A ≤ (Y+1)*(Y+2)*(Y+3)*(1/2*A+15/8*B+13/4*C+63/16*D) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (core_nn hx hy)
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg (show 0 ≤ Y+1 by positivity)
    (tail_nn hx hy))
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (Y+1)*(Y+2) by positivity)
  unfold poly innerPoly tailPoly
  unfold innerPoly tailPoly at h₁
  unfold tailPoly at h₂
  linarith only [h₁,h₂,h₃]

theorem floor_bound (hp : 10 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    ((p:ℝ)-2)^2*poly ((s:ℝ)+q) t ≤
      ((t:ℝ)+1)*(t+2)*(t+3)*prevRate p s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (SevenMoment.first_step (by omega : 7 ≤ p) hs hq hr t) (SevenMoment.next_step (by omega : 7 ≤ p) hs hq hr t)
    (SevenMoment.last_step (by omega : 7 ≤ p) hs hq hr t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by omega : 1 ≤ p) _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_left (four_terms hp hs q t)
      (show 0 ≤ ((t:ℝ)+1)*(t+2)*(t+3) by positivity)]

end Trio

end Patterns.Weighted.AxisFlow
