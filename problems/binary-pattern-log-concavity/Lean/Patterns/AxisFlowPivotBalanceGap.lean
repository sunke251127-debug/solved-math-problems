import Patterns.AxisFlowPivotBalanceSum

/-!
# A signed coefficient test for the second cutoff

A reserve of one third in the ordered grid uses only one sixth in the
row determinant. For scores at least four this leaves a strict margin
even when the free row has order one above the score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem balance_reserve (hk : 4 ≤ k) (hs : 1 ≤ s) (hu : s ≤ k+1) :
    scoreLift s*(2/3)+1/6 < (scoreLift s-1)*((k:ℝ)+1) := by
  have hh : (s:ℝ) ≤ k+1 := by exact_mod_cast hu
  have ht : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hh,ht,score_lift_mul hs,
    congrArg (fun x : ℝ => x*k) (score_lift_mul hs)]

theorem HitBalance.second {W : ℕ → ℕ → ℝ}
    (h : HitBalance c.k (scoreLift (orderAt c)/3) (1/3) W
      (liftLeft c) (hitCoeff c c.k) (hitCoeff c (c.k+1)))
    (hc : HitCredit (c.k+2) (hitCoeff c c.k) W) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    (2-z)/3 < c.gap z := by
  have hs := lift_order_pos c
  obtain ⟨hl,_,hu⟩ := slot_range c
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (c.row z c.k))
  rw [Center.gap,mul_assoc,sub_mul 1,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  apply lt_of_mul_lt_mul_left _ (score_lift_pos hs).le
  linarith only [h.row hc hz,mul_lt_mul_of_pos_right
    (balance_reserve hk hs (by omega)) (sq_pos_of_pos hi)]

end Patterns.Weighted.AxisFlow
