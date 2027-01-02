import Patterns.AxisFlowTransportCore

/-!
# Log-concavity across scores at each fixed number of hits

The cross terms between different boundaries are bounded separately.
At zero slots on the lower row the second contribution is absent.
The result still holds for any nonnegative integer boundary weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem merge_diagonal {a b c : ℝ} (hx : 0 ≤ x)
    (h₀ : A*C ≤ B*B) (h₁ : A*c ≤ B*b) (h₂ : a*C ≤ b*B) (h₃ : a*c ≤ b*b) :
    (A+x*a)*(C+x*c) ≤ (B+x*b)^2 := by
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ hx,mul_le_mul_of_nonneg_left h₂ hx,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg x)]

theorem term_diagonal (hp : 1 ≤ p) (b s n r i a : ℕ) :
    Space.term p b s n r i a * Space.term p b (s+2) n (r+2) i a ≤
      Space.term p b (s+1) n (r+1) i a ^ 2 := by
  cases r with
  | zero =>
    simp only [Space.term]
    have hh := merge_diagonal (a:=0) (Nat.cast_nonneg (α:=ℝ) b)
      (core_outer hp (show 0 ≤ 1 by decide) s n i a)
      (core_outer hp (le_refl 0) s n i a)
      (by rw [zero_mul]; exact mul_nonneg (Space.core_nn _ _ _ _ _ _) (Space.core_nn _ _ _ _ _ _))
      (by rw [zero_mul]; exact mul_nonneg (Space.core_nn _ _ _ _ _ _) (Space.core_nn _ _ _ _ _ _))
    simpa only [mul_zero,add_zero] using hh
  | succ r =>
    simp only [Space.term]
    exact merge_diagonal (Nat.cast_nonneg b)
      (core_outer hp (by omega : r+1 ≤ r+2) s n i a)
      (core_outer hp (le_refl (r+1)) s n i a)
      (core_outer hp (by omega : r ≤ r+2) s n i a)
      (core_outer hp (by omega : r ≤ r+1) s n i a)

theorem hit_diagonal (c : Center) (i : ℕ) :
    hitCoeff c (c.k-1) i * hitCoeff c (c.k+1) i ≤ hitCoeff c c.k i ^ 2 := by
  have hk := c.hk
  have he := term_diagonal c.hp (boundary c) (c.k-1+degreeShift c) c.n
    (c.k-1+rowShift c) i (offset c)
  rw [show c.k-1+degreeShift c+2 = c.k+1+degreeShift c by omega,
    show c.k-1+rowShift c+2 = c.k+1+rowShift c by omega,
    show c.k-1+degreeShift c+1 = c.k+degreeShift c by omega,
    show c.k-1+rowShift c+1 = c.k+rowShift c by omega] at he
  exact he

end Patterns.Weighted.AxisFlow
