import Patterns.AxisFlowPivotFiveSteps

/-!
# A cubic lower bound for the preceding hit

The expression in s plus q is written in nested form. The two
inner coefficients are nonnegative even when the length exceeds
the first positive range of an individual moment estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

def tailPoly (X Y : ℝ) := 5*(Y+3)+thirdWeight X Y

def innerPoly (X Y : ℝ) := 10*(Y+2)*(Y+3)+tailPoly X Y*secondWeight X Y

def poly (X Y : ℝ) := 10*(Y+1)*(Y+2)*(Y+3)+innerPoly X Y*firstWeight X Y

theorem tail_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ tailPoly X Y := by
  unfold tailPoly thirdWeight
  linarith only [hx,hy]

theorem inner_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ innerPoly X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he]
  unfold innerPoly tailPoly secondWeight thirdWeight
  ring_nf
  positivity

theorem combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (ha : firstWeight X Y*A ≤ (Y+1)*B)
    (hb : secondWeight X Y*B ≤ (Y+2)*C)
    (hc : thirdWeight X Y*C ≤ (Y+3)*D) :
    poly X Y*A ≤ (Y+1)*(Y+2)*(Y+3)*(10*A+10*B+5*C+D) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (inner_nn hx hy)
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg
    (show 0 ≤ Y+1 by positivity) (tail_nn hx hy))
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (Y+1)*(Y+2) by positivity)
  unfold poly innerPoly tailPoly
  unfold innerPoly tailPoly at h₁
  unfold tailPoly at h₂
  linarith only [h₁,h₂,h₃]

theorem floor_bound (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    poly ((s:ℝ)+q) t ≤ ((t:ℝ)+1)*(t+2)*(t+3)*prevRate 5 s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (first_step hs hq hr t) (second_step hs hq hr t) (third_step hs hq hr t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by decide : 1 ≤ 5) _ _ _)]
  exact he.trans (mul_le_mul_of_nonneg_left (four_terms (by omega) q t) (by positivity))

end FiveMoment

end Patterns.Weighted.AxisFlow
