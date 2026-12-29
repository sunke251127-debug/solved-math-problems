import Patterns.AxisFlowRowThreeTerms

/-!
# A square identity for the marked even row

Write x,y,u for the three single-tile binomial tests.
The first even case leaves two exact squares. Increasing
the index contributes only nonnegative terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem outer_product (m : Model Z) (n s a : ℕ) :
    shifted n s a*shifted n s (a+3) ≤ shifted n s (a+1)*shifted n s (a+2) := by
  have hf := Fibre.bare_kernel (Fibre.short_path (Or.inr (show 3=3 by rfl)) m.hz)
    (show 0 ≤ s+1 by omega)
  have h := hf.translate (show a ≤ a+2 by omega) (show n ≤ n+1 by omega)
  rw [show n-(a+2)=n+1-(a+3) by omega,show n-a=n+1-(a+1) by omega] at h
  simp only [track_at,row] at h
  exact (mul_comm _ _).le.trans h

theorem odd_square (hi : 2 ≤ i) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    6*(x*y) ≤ ((i:ℝ)+1)*(x+y+u)^2 := by
  have h : 2 ≤ (i:ℝ) := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (x+y+u)),sq_nonneg (x-y),
    mul_nonneg hx hy,mul_nonneg (add_nonneg hx hy) hu,sq_nonneg u]

theorem even_square (hi : 1 ≤ i) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    3*(2*(i:ℝ)+3)*(x*y+x*u+y*u) ≤ (((i:ℝ)+1)*(x+y+u)+u)^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  push_cast
  rw [← sub_nonneg]
  apply le_trans (show 0 ≤ 15/4*(x-y)^2+1/4*(x+y-6*u)^2 by positivity)
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem odd_bound (m : Model Z) (hi : 2 ≤ i) (s n : ℕ) :
    3*((2*(i:ℝ)+1)+1)*(m.z^i)^2*(shifted n s (3*i)*shifted n s (3*i+3)) ≤
      value m n (2*i+1) s ^ 2 := by
  have hx := Fibre.shift_nn n s (3*i+1)
  have hy := Fibre.shift_nn n s (3*i+2)
  have hu := Fibre.shift_nn n s (3*i+3)
  have hc := (mul_le_mul_of_nonneg_left (outer_product m n s (3*i)) (by norm_num : (0:ℝ) ≤ 6)).trans
    (odd_square hi hx hy hu)
  have hb := odd_terms m s n i 0
  rw [zero_add] at hb
  have hz := m.hz
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (m.z^i)^2*((i:ℝ)+1) by positivity)]

end RowNewton

end Patterns.Weighted.AxisFlow
