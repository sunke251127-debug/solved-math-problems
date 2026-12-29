import Patterns.AxisFlowPivotWalk

/-!
# A quantitative diagonal inequality at every fixed hit count

Split the possible first edge on the left and right independently.
All four terms have the same bound, so the estimate survives
recombination even at the first positive score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem merge_gain {a b c : ℝ} (hx : 0 ≤ x)
    (h₀ : X*(A*C) ≤ Y*(B*B)) (h₁ : X*(A*c) ≤ Y*(B*b))
    (h₂ : X*(a*C) ≤ Y*(b*B)) (h₃ : X*(a*c) ≤ Y*(b*b)) :
    X*((A+x*a)*(C+x*c)) ≤ Y*(B+x*b)^2 := by
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ hx,mul_le_mul_of_nonneg_left h₂ hx,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg x)]

theorem term_gain (hp : 1 ≤ p) (hs : r ≤ s+1) (b n i a : ℕ) :
    ((s:ℝ)+2)*(Space.term p b s n r i a * Space.term p b (s+2) n (r+2) i a) ≤
      ((s:ℝ)+1)*Space.term p b (s+1) n (r+1) i a ^ 2 := by
  cases r with
  | zero =>
    simp only [Space.term]
    have hh := merge_gain (a:=0) (Nat.cast_nonneg (α:=ℝ) b)
      (core_gain hp (show 0 ≤ 1 by decide) hs n i a)
      (core_gain hp (le_refl 0) hs n i a)
      (by
        rw [zero_mul,mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (Space.core_nn _ _ _ _ _ _) (Space.core_nn _ _ _ _ _ _)))
      (by
        rw [zero_mul,mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (Space.core_nn _ _ _ _ _ _) (Space.core_nn _ _ _ _ _ _)))
    simpa only [mul_zero,add_zero] using hh
  | succ r =>
    simp only [Space.term]
    exact merge_gain (Nat.cast_nonneg b)
      (core_gain hp (by omega : r+1 ≤ r+2) hs n i a)
      (core_gain hp (le_refl (r+1)) hs n i a)
      (core_gain hp (by omega : r ≤ r+2) (by omega : r ≤ s+1) n i a)
      (core_gain hp (by omega : r ≤ r+1) (by omega : r ≤ s+1) n i a)

theorem hit_diagonal_gain (c : Center) (i : ℕ) :
    ((orderAt c:ℝ)+1)*(hitCoeff c (c.k-1) i * hitCoeff c (c.k+1) i) ≤
      orderAt c * hitCoeff c c.k i ^ 2 := by
  have hk := c.hk
  have hr := slot_range c
  unfold slotsAt orderAt at hr
  have he := term_gain c.hp (by omega : c.k-1+rowShift c ≤ c.k-1+degreeShift c+1)
    (boundary c) c.n i (offset c)
  rw [show c.k-1+degreeShift c+2 = c.k+1+degreeShift c by omega,
    show c.k-1+rowShift c+2 = c.k+1+rowShift c by omega,
    show c.k-1+degreeShift c+1 = c.k+degreeShift c by omega,
    show c.k-1+rowShift c+1 = c.k+rowShift c by omega] at he
  have hh : ((c.k-1+degreeShift c:ℕ):ℝ)+1 = orderAt c := by
    unfold orderAt
    exact_mod_cast (by omega : c.k-1+degreeShift c+1=c.k+degreeShift c)
  rw [show ((c.k-1+degreeShift c:ℕ):ℝ)+2 = (orderAt c:ℝ)+1 by linarith only [hh],hh] at he
  exact he

end Patterns.Weighted.AxisFlow
