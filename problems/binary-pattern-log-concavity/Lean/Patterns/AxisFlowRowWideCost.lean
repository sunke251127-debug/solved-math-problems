import Patterns.AxisFlowRowWideExtra

/-!
# One denominator for both Cassini errors

The factor twice the width pays both the mixed term in the even
row and the endpoint product in the odd row. The same
estimate therefore works from the first nontrivial pair.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem six_le (hi : 1 ≤ i) : 6*(2*(i:ℝ)+3) ≤ 8*((i:ℝ)+1)^2 := by
  have ha : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  linarith only [ha,sq_nonneg ((i:ℝ)-1)]

theorem inside_eight (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (n s a : ℕ) : 8*(shifted n s a*shifted n s (a+p)) ≤ inside p n s a^2 := by
  have hx : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  exact (mul_le_mul_of_nonneg_right (by linarith only [hx,sq_nonneg ((p:ℝ)-4)] :
      8 ≤ ((p:ℝ)-1)^2) (mul_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _))).trans
    (inside_square m hh (by omega) _ _ _)

theorem at_width (hp : 4 ≤ p) : 5*(6:ℝ) ≤ 8*(p:ℝ) := by
  have hx : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  linarith only [hx]

theorem scaled_le (ha : 5*A ≤ 8*(p:ℝ)) (hi : 1 ≤ i) :
    A*(2*(i:ℝ)+3) ≤ 2*(p:ℝ)*((i:ℝ)+1)^2 := by
  have hx : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hy : 4*(2*(i:ℝ)+3) ≤ 5*((i:ℝ)+1)^2 := by
    linarith only [hx,sq_nonneg ((i:ℝ)-1)]
  linarith only [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ 2*(i:ℝ)+3 by positivity)]

theorem inside_twice (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (n s a : ℕ) : 2*(p:ℝ)*(shifted n s a*shifted n s (a+p)) ≤ inside p n s a^2 := by
  have hx : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  exact (mul_le_mul_of_nonneg_right (by linarith only [hx,sq_nonneg ((p:ℝ)-4)] :
      2*(p:ℝ) ≤ ((p:ℝ)-1)^2) (mul_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _))).trans
    (inside_square m hh (by omega) _ _ _)

theorem scaled_odd (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (hA : 0 ≤ A) (ha : 5*A ≤ 8*(p:ℝ)) (hi : 1 ≤ i) (s n : ℕ) :
    A*((2*(i:ℝ)+1)+1)*(m.z^i)^2*(shifted n s (p*i)*shifted n s (p*i+p)) ≤
      entryAt m p n (2*i+1) s ^ 2 := by
  have hx := Fibre.shift_nn n s (p*i)
  have hy := Fibre.shift_nn n s (p*i+p)
  have ht := inside_nn p n s (p*i)
  have hz := m.hz
  have hb := ordinary m p s n i 0
  rw [zero_add,span_split (by omega : 1 ≤ p)] at hb
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  have hc : 2*(p:ℝ)*(shifted n s (p*i)*shifted n s (p*i+p)) ≤
      (inside p n s (p*i)+shifted n s (p*i+p))^2 :=
    (inside_twice m hh hp _ _ _).trans (pow_le_pow_left₀ ht (le_add_of_nonneg_right hy) 2)
  have hd : A*((2*(i:ℝ)+1)+1) ≤ 2*(p:ℝ)*((i:ℝ)+1)^2 := by
    linarith only [scaled_le ha hi,hA]
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (m.z^i)^2*((i:ℝ)+1)^2 by positivity),mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (m.z^i)^2*(shifted n s (p*i)*shifted n s (p*i+p)) by positivity)]

theorem odd_cost (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (hi : 1 ≤ i) (s n : ℕ) :
    6*((2*(i:ℝ)+1)+1)*(m.z^i)^2*(shifted n s (p*i)*shifted n s (p*i+p)) ≤
      entryAt m p n (2*i+1) s ^ 2 :=
  scaled_odd m hh hp (by norm_num) (at_width hp) hi s n

end WideRow

end Patterns.Weighted.AxisFlow
