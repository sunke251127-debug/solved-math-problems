import Patterns.FiniteAxisUniversal

/-!
# Integer polynomials for kernel-checked finite comparisons

Lists store coefficients from the constant term up. The definitions
used for computation are independent of the real-valued semantics.
All identities below hold at all real arguments.
-/

namespace Patterns.Weighted.FiniteAxis.IntPoly

abbrev Coeff := List ℤ

noncomputable def value (z : ℝ) : Coeff → ℝ
  | [] => 0
  | a :: f => a + z * value z f

def add : Coeff → Coeff → Coeff
  | [], g => g
  | a :: f, [] => a :: f
  | a :: f, b :: g => (a+b) :: add f g

def times (c : ℤ) : Coeff → Coeff
  | [] => []
  | a :: f => (c*a) :: times c f

def mul : Coeff → Coeff → Coeff
  | [], _ => []
  | a :: f, g => add (times a g) (0 :: mul f g)

def shift : ℕ → Coeff → Coeff
  | 0, f => f
  | i+1, f => 0 :: shift i f

variable (z : ℝ)

theorem value_add (f g : Coeff) :
    value z (add f g) = value z f + value z g := by
  induction f generalizing g with
  | nil => simp [add,value]
  | cons a f ih =>
    cases g with
    | nil => simp [add,value]
    | cons b g => rw [add,value,ih,value,value,Int.cast_add]; ring

theorem value_times (c : ℤ) (f : Coeff) :
    value z (times c f) = c * value z f := by
  induction f with
  | nil => simp [times,value]
  | cons a f ih => rw [times,value,ih,value,Int.cast_mul]; ring

theorem value_mul (f g : Coeff) :
    value z (mul f g) = value z f * value z g := by
  induction f with
  | nil => simp [mul,value]
  | cons a f ih =>
    rw [mul,value_add,value_times,value,value,ih,Int.cast_zero]
    ring

theorem value_shift (i : ℕ) (f : Coeff) :
    value z (shift i f) = z^i * value z f := by
  induction i with
  | zero => simp [shift]
  | succ i ih => rw [shift,value,ih,Int.cast_zero,pow_succ]; ring

end Patterns.Weighted.FiniteAxis.IntPoly
