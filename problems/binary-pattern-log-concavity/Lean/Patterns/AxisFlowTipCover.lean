import Patterns.AxisFlowTipEvens

/-!
# Covering the endpoint products

The middle coefficient contains all the one-step lengths.
For even boundary rows we include the first ordinary term too.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer RowNewton WideRow

variable {p k s n a b i j q w u v t d r l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}
variable {Z : ℝ} {m : Model Z} {bnd : Bool}

namespace Third

theorem odd_bound (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hp : p=4 ∨ p=5)
    (hk : 4 ≤ k) (hr : k ≤ 2*i+1) (s n : ℕ) (bnd : Bool) :
    price k (costAt p k bnd)*(m.z^i)^2*(shifted n s (p*i)*shifted n s (p*i+p)) ≤
      entryAt m p n (2*i+1) s ^ 2 := by
  have hx := Fibre.shift_nn n s (p*i)
  have hy := Fibre.shift_nn n s (p*i+p)
  have ht := inside_nn p n s (p*i)
  have hz := m.hz
  have hb := WideRow.ordinary m p s n i 0
  rw [zero_add,span_split (by omega : 1 ≤ p)] at hb
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  have hc : ((p:ℝ)-1)^2*(shifted n s (p*i)*shifted n s (p*i+p)) ≤
      (inside p n s (p*i)+shifted n s (p*i+p))^2 :=
    (inside_square m hh (by omega) _ _ _).trans (pow_le_pow_left₀ ht (le_add_of_nonneg_right hy) 2)
  have hd := odd_price hp hk hr bnd
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (m.z^i)^2*((i:ℝ)+1)^2 by positivity),mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (m.z^i)^2*(shifted n s (p*i)*shifted n s (p*i+p)) by positivity)]

theorem even_bound (hh : Fibre.SmoothPath p m.z) (hp : p=4 ∨ p=5)
    (hk : 4 ≤ k) (hr : k ≤ 2*i+2) (he : m.boundary=1) (s n : ℕ) :
    price k (costAt p k true)*(m.z^i)^2*(shifted n s (p*i+p)*
      (shifted n s (p*i)+inside p n s (p*i))) ≤ entryAt m p n (2*i+2) s^2 := by
  have hx := Fibre.shift_nn n s (p*i)
  have hy := Fibre.shift_nn n s (p*i+p)
  have ht := inside_nn p n s (p*i)
  have hz := m.hz
  have hb := boundary_terms he (show 1 ≤ p by omega) n s i
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  have hc := scaled_square (inside_twice m hh (by omega) n s (p*i))
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (m.z^i)^2*((i:ℝ)+1)^2 by positivity),mul_le_mul_of_nonneg_right (even_price hp hk hr)
    (show 0 ≤ (m.z^i)^2*(shifted n s (p*i+p)*(shifted n s (p*i)+inside p n s (p*i)))
      by positivity)]

end Third

end Patterns.Weighted.AxisFlow
