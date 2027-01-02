import Patterns.AxisFlowUlcCompare

/-!
# A bound for the change of the marked share

In cross-product form the odds comparison has no denominator.
The share inequality therefore survives the endpoint at which the
unmarked contribution is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem odds_cross (hp : 1 ≤ p) (ht : t ≤ n) (hq : q ≤ s+1) (w : ℕ) :
    boxes p s q n * prior (boxes p s (w+1)) t ≤
      4 * prior (boxes p s (q+1)) n * boxes p s w t := by
  cases t with
  | zero =>
    rw [prior,mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (prior_nn (boxes_nn _ _ _) n)) (boxes_nn _ _ _ _)
  | succ t =>
    cases n with
    | zero => omega
    | succ n =>
      have he := odds_four hp (show t ≤ n by omega) hq w
      unfold hitOdds at he
      rw [← mul_div_assoc,div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)] at he
      rw [prior,prior]
      linarith only [he]

theorem share_third (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (he : A*D ≤ 4*B*C) :
    3*(A*D-B*C) ≤ (A+B)*(C+D) := by
  have hh : A*D ≤ A*C+B*D := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (A*C-B*D),mul_le_mul_of_nonneg_left he (mul_nonneg ha hd)]
  linarith only [hh,he]

theorem share_adjust {a c : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (he : A*D ≤ 4*B*C) (hx : 0 ≤ x) (hl : a = (1+x)*A) (hr : c ≤ (1-x)*C) :
    (a+B)*(c+D) ≤ (1+x/3)*((A+B)*(C+D)) := by
  have hh := share_third ha hb hc hd he
  subst a
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hr (le_refl D))
    (show 0 ≤ (1+x)*A+B by positivity)
  linarith only [h1,mul_le_mul_of_nonneg_left hh hx,show 0 ≤ x^2*A*C by positivity]

end Patterns.Weighted.AxisFlow
