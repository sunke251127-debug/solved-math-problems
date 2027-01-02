import Patterns.AxisFlowPathLineTrack

/-!
# A fixed-degree cost from five slots onward

For at least five slots the endpoint errors can be multiplied by ten times the next score. Both parities use the same quadratic bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton WideRow

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem rate (hp : 4 ≤ p) (hi : 2 ≤ i) :
    10*(2*(i:ℝ)+3) ≤ 2*(p:ℝ)*((i:ℝ)+1)^2 := by
  have hx : (2:ℝ) ≤ i := by exact_mod_cast hi
  have hy : (4:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [hx,sq_nonneg ((i:ℝ)-2),
    mul_le_mul_of_nonneg_right hy (sq_nonneg ((i:ℝ)+1))]

theorem odd_cost (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (hi : 2 ≤ i) (s n : ℕ) :
    10*((2*(i:ℝ)+1)+1)*(m.z^i)^2*(shifted n s (p*i)*shifted n s (p*i+p)) ≤
      entryAt m p n (2*i+1) s ^ 2 := by
  have hx := Fibre.shift_nn n s (p*i)
  have hy := Fibre.shift_nn n s (p*i+p)
  have ht := inside_nn p n s (p*i)
  have hz := m.hz
  have hb := WideRow.ordinary m p s n i 0
  rw [zero_add,span_split (by omega : 1 ≤ p)] at hb
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  have hc : 2*(p:ℝ)*(shifted n s (p*i)*shifted n s (p*i+p)) ≤
      (inside p n s (p*i)+shifted n s (p*i+p))^2 :=
    (inside_twice m hh hp _ _ _).trans (pow_le_pow_left₀ ht (le_add_of_nonneg_right hy) 2)
  have hd : 10*((2*(i:ℝ)+1)+1) ≤ 2*(p:ℝ)*((i:ℝ)+1)^2 := by
    linarith only [rate hp hi,Nat.cast_nonneg (α:=ℝ) i]
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (m.z^i)^2*((i:ℝ)+1)^2 by positivity),mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (m.z^i)^2*(shifted n s (p*i)*shifted n s (p*i+p)) by positivity)]

theorem even_cost (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (he : m.boundary=1) (hi : 2 ≤ i) (s n : ℕ) :
    10*(2*(i:ℝ)+3)*(m.z^i)^2*(shifted n s (p*i+p)*
      (shifted n s (p*i)+inside p n s (p*i))) ≤ entryAt m p n (2*i+2) s^2 := by
  have hx := Fibre.shift_nn n s (p*i)
  have hy := Fibre.shift_nn n s (p*i+p)
  have ht := inside_nn p n s (p*i)
  have hz := m.hz
  have hb := boundary_terms he (show 1 ≤ p by omega) n s i
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  have hc := scaled_square (inside_twice m hh hp n s (p*i))
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (m.z^i)^2*((i:ℝ)+1)^2 by positivity),mul_le_mul_of_nonneg_right (rate hp hi)
    (show 0 ≤ (m.z^i)^2*(shifted n s (p*i+p)*(shifted n s (p*i)+inside p n s (p*i)))
      by positivity)]

end PathLine

end Patterns.Weighted.AxisFlow
