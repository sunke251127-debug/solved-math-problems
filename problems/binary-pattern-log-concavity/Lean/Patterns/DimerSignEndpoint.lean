import Patterns.DimerSignBalance

/-!
# Compare the endpoints of one interval

Moving right by a positive number of steps makes the second slack
smaller. If it also goes below the original first slack then the
asymmetric product H can only decrease. This is strict if the
initial product was positive.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {x y u v : ℤ}

theorem H_mul (s : ℕ) (x y : ℤ) :
    H s x y * ((s:ℝ)+1) = D s x * D s y * ((s:ℝ)+y+1) := by
  rw [H,mul_assoc,D_raise,mul_assoc]

theorem H_nonneg (s : ℕ) (x y : ℤ) : 0 ≤ H s x y :=
  mul_nonneg (D_nonneg _ _) (D_nonneg _ _)

theorem H_strict (s : ℕ) (ht : x+y=u+v) (hv : v ≤ x) (hy : v < y)
    (hp : 0 < H s x y) : H s u v < H s x y := by
  rcases (H_nonneg s u v).eq_or_lt with he|he
  · exact he.symm.trans_lt hp
  have hv' : 0 ≤ v := by
    by_contra h
    rw [H,D_neg _ (lt_of_not_ge h),mul_zero] at he
    exact (lt_irrefl _ he)
  have hb : D s u * D s v ≤ D s x * D s y := by
    rw [mul_comm (D s u)]
    exact balance s (by omega) hv hy.le
  have hl : (v:ℝ) < y := by exact_mod_cast hy
  have ht' : 0 ≤ (v:ℝ) := by exact_mod_cast hv'
  have hxy := mul_pos (D_pos s (hv'.trans hv)) (D_pos s (hv'.trans hy.le))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (s:ℝ)+1 by positivity)
  rw [H_mul,H_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (by positivity))
    (mul_lt_mul_of_pos_left (by linarith only [hl]) hxy)

theorem endpoint (s : ℕ) (ht : x+y=u+v) (hv : v ≤ x) (hy : v < y) :
    H s u v ≤ H s x y := by
  by_cases h : 0 < H s x y
  · exact (H_strict s ht hv hy h).le
  have hv' : v < 0 := by
    by_contra hh
    have hn := le_of_not_gt hh
    exact h (mul_pos (D_pos s (hn.trans hv)) (D_pos _ (hn.trans hy.le)))
  rw [H,D_neg _ hv',mul_zero]
  exact H_nonneg _ _ _

end Patterns.Weighted.DimerSign
