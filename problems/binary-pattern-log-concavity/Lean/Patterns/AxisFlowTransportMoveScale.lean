import Patterns.AxisFlowTransportWindowMove

/-!
# The cost of one displacement

Keep both successive length factors. The excess is exactly
the cost times the distortion factor, with no extra constant.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def moveFactor (X Y : ℝ) :=
  (X+Y+1)*(X+Y+2)/((X+1)*(X+2))

def moveCost (X Y : ℝ) :=
  Y^2*(2*X+Y+3)^2/((X+1)*(X+2)*(X+Y+1)*(X+Y+2))

theorem move_factor_pos (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 < moveFactor X Y := by
  unfold moveFactor
  positivity

theorem move_factor_square (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (moveFactor X Y-1)^2 = moveCost X Y*moveFactor X Y := by
  unfold moveFactor moveCost
  field_simp
  <;> ring

theorem move_dilute {Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : Y ≤ Z) :
    (2*X+Z+3)^2*((X+Y+1)*(X+Y+2)) ≤
      (2*X+Y+3)^2*((X+Z+1)*(X+Z+2)) := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ Z=Y+u := ⟨Z-Y,by linarith,by ring⟩
  rw [he,← sub_nonneg]
  ring_nf
  positivity

theorem move_scale {Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 1 ≤ Z) :
    moveCost X (Y*Z) ≤ Z^2*moveCost X Y := by
  have hz' : 0 < Z := by linarith only [hz]
  rw [moveCost,moveCost,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (move_dilute hx hy (le_mul_of_one_le_right hy hz))
    (show 0 ≤ Z^2*Y^2*(X+1)*(X+2) by positivity)]

end Patterns.Weighted.AxisFlow
