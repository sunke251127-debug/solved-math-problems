import Patterns.AxisFlowTransportPureCost

/-!
# Displacement estimates at width ten

Take the single-hit inequality from length nine, or the
unrestricted inequality from length sixteen.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ten_length_bound (hx : 5 ≤ X) (hd : 1 ≤ d)
    (hw : 16 ≤ t ∨ d=1 ∧ 9 ≤ t) :
    48*(8*(d:ℝ)-1)^2*(X+1)*(X+3)*((t:ℝ)+2)*(t+3) ≤
      (d:ℝ)^2*(11*((t:ℝ)+1)*tenPoly X t) := by
  rcases hw with ht|⟨rfl,ht⟩
  · have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hh : (8*(d:ℝ)-1)^2 ≤ 64*(d:ℝ)^2 := by linarith only [hd']
    have hx' : 0 < X := by linarith
    linarith only [mul_le_mul_of_nonneg_left
      (ten_many_square hx (by exact_mod_cast ht : (16:ℝ) ≤ t)) (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ (X+1)*(X+3)*((t:ℝ)+2)*(t+3) by positivity)]
  push_cast
  linarith only [ten_single_square hx (by exact_mod_cast ht : (9:ℝ) ≤ t)]

theorem ten_length (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k)
    (hd : 1 ≤ d) (hw : 16 ≤ t ∨ d=1 ∧ 9 ≤ t) :
    DirectCost 10 s q t d (fullCost 10 k s q t (11/12)) := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  apply pure_length_cost
  push_cast
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+2)*(t+3) by positivity)
  linarith only [ten_length_bound hx hd hw,
    mul_le_mul_of_nonneg_right (ten_floor (hk.trans hs) hq (hr.trans hs) t)
      (show 0 ≤ ((t:ℝ)+1)*(d:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right (moment_slots hs hr)
      (show 0 ≤ (8*(d:ℝ)-1)^2*((t:ℝ)+2)*(t+3) by positivity)]

end Patterns.Weighted.AxisFlow
