import Patterns.AxisFlowRowWideCost

/-!
# Even rows with an initial boundary

The extra ordinary tile gives an additional multiple of
the last term. Its coefficient pays for the entire
interior sum in the endpoint error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem even_square (hp : 4 ≤ p) (hy : 0 ≤ y) (ht : 0 ≤ u) (ha : 8*(x*y) ≤ u^2) :
    8*(y*(x+u)) ≤ (u+(p:ℝ)*y)^2 := by
  have hx : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  linarith only [ha,mul_le_mul_of_nonneg_right hx (mul_nonneg hy ht),sq_nonneg ((p:ℝ)*y)]

theorem scaled_square (ha : 2*(p:ℝ)*(x*y) ≤ u^2) :
    2*(p:ℝ)*(y*(x+u)) ≤ (u+(p:ℝ)*y)^2 := by
  linarith only [ha,sq_nonneg ((p:ℝ)*y)]

theorem scaled_even (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (ha : 5*A ≤ 8*(p:ℝ)) (he : m.boundary=1) (hi : 1 ≤ i) (s n : ℕ) :
    A*(2*(i:ℝ)+3)*(m.z^i)^2*(shifted n s (p*i+p)*
      (shifted n s (p*i)+inside p n s (p*i))) ≤ entryAt m p n (2*i+2) s^2 := by
  have hx := Fibre.shift_nn n s (p*i)
  have hy := Fibre.shift_nn n s (p*i+p)
  have ht := inside_nn p n s (p*i)
  have hz := m.hz
  have hb := boundary_terms he (show 1 ≤ p by omega) n s i
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  have hc := scaled_square (inside_twice m hh hp n s (p*i))
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (m.z^i)^2*((i:ℝ)+1)^2 by positivity),mul_le_mul_of_nonneg_right (scaled_le ha hi)
    (show 0 ≤ (m.z^i)^2*(shifted n s (p*i+p)*(shifted n s (p*i)+inside p n s (p*i)))
      by positivity)]

theorem even_cost (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (he : m.boundary=1) (hi : 1 ≤ i) (s n : ℕ) :
    6*(2*(i:ℝ)+3)*(m.z^i)^2*(shifted n s (p*i+p)*
      (shifted n s (p*i)+inside p n s (p*i))) ≤ entryAt m p n (2*i+2) s^2 :=
  scaled_even hh hp (at_width hp) he hi s n

end WideRow

end Patterns.Weighted.AxisFlow
