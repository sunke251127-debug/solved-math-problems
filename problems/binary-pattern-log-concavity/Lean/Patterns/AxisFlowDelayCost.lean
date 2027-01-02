import Patterns.AxisFlowDelayProduct

/-!
# Keeping the distance in the reverse cost

Increase the larger slot count to its last possible value.
The denominator then retains twice the hit distance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

def cost (k q d : ℕ) :=
  (4*((k:ℝ)+1)+(q+1:ℝ)+d)^2/(4*((k:ℝ)+1)^2*(q+1)*(q+1+2*d))

theorem extension (hx : 0 < X) (hy : X ≤ Y) (hu : Y ≤ U) :
    (Y-X)^2/(X*Y) ≤ (U-X)^2/(X*U) := by
  have h₁ : 0 < Y := hx.trans_le hy
  have h₂ : 0 < U := h₁.trans_le hu
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg hx.le (mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr (mul_le_mul hy (hy.trans hu) hx.le h₁.le)))]

theorem bound (hx : 0 < X) (hy : X ≤ Y) (hu : Y ≤ X+2*D) (hn : 0 < L) (hd : 0 ≤ D) :
    (upperFactor X Y (8*L)-1)^2 ≤
      (D^2*((4*L+X+D)^2/(4*L^2*X*(X+2*D))))*upperFactor X Y (8*L) := by
  have h₁ := hx.trans_le hy
  apply (upper_joined hx hy (by positivity : 0 < 8*L)).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold upperFactor; positivity)
  have hm := pow_le_pow_left₀ (show 0 ≤ 1+(X+Y)/(8*L) by positivity)
    (show 1+(X+Y)/(8*L) ≤ 1+(X+(X+2*D))/(8*L) by
      gcongr) 2
  apply (mul_le_mul (extension hx hy hu) hm (sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

end SlotDelay

end Patterns.Weighted.AxisFlow
