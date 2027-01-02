import Patterns.DimerSignChoose

/-!
# Weights for tilings with a given number of dimers

Translation by (1,1) leaves the upper index of the binomial
coefficient fixed. The ordinary one-step ratio uses two of the
three binomial recurrences, without any division at the edge.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {a i : ℤ}

def W (a i : ℤ) := bin (a-i) i

def tiles (a i : ℤ) : ℕ :=
  if 0 ≤ i ∧ 2*i ≤ a then (a-i).toNat.choose i.toNat else 0

theorem tiles_cast (a i : ℤ) : (tiles a i:ℝ) = W a i := by
  unfold tiles W bin
  by_cases h : 0 ≤ i ∧ 2*i ≤ a
  · rw [if_pos h,if_pos (by omega)]
  rw [if_neg h,if_neg (by omega),Nat.cast_zero]

theorem W_nonneg (a i : ℤ) : 0 ≤ W a i := bin_nonneg _ _

theorem W_pos (h : 0 ≤ i) (h' : 2*i ≤ a) : 0 < W a i :=
  bin_pos h (by omega)

theorem W_out (h : i < 0 ∨ a < 2*i) : W a i = 0 := bin_out (by omega)

theorem W_bounds (h : 0 < W a i) : 0 ≤ i ∧ 2*i ≤ a := by
  by_contra hh
  exact h.ne' (W_out (by omega))

theorem W_shift (a i : ℤ) :
    W (a+1) (i+1) * ((i:ℝ)+1) = W a i * ((a:ℝ)-2*i) := by
  have he := horizontal (a-i) i
  rw [Int.cast_sub,show (a:ℝ)-i-i=a-2*i by ring] at he
  rw [W,W,show a+1-(i+1)=a-i by omega]
  exact he

theorem W_step (a i : ℤ) :
    W a (i+1) * (((i:ℝ)+1)*(a-i)) = W a i * (((a:ℝ)-2*i)*(a-2*i-1)) := by
  have he := vertical (a-i) (i+1)
  rw [Int.cast_sub,Int.cast_add,Int.cast_one,
    show (a:ℝ)-i-(i+1)=a-2*i-1 by ring] at he
  have ht := horizontal (a-i) i
  rw [Int.cast_sub,show (a:ℝ)-i-i=a-2*i by ring] at ht
  rw [W,W,show a-(i+1)=a-i-1 by omega]
  calc
    _ = bin (a-i-1) (i+1) * ((a:ℝ)-i) * (i+1) := by ring
    _ = bin (a-i) (i+1) * ((i:ℝ)+1) * (a-2*i-1) := by rw [he]; ring
    _ = _ := by rw [ht,mul_assoc]

end Patterns.Weighted.DimerSign
