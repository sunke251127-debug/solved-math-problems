import Patterns.AxisFlowTipPrice

/-!
# Comparison constants for an odd row

A pair of endpoints is bounded by the inner p−1 lengths.
We only need k ≤ 2i+1 to pay for the whole odd error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

namespace Third

theorem price_le (ht : t ≤ 2*k+1) (hu : (t:ℝ) ≤ U) (hv : 0 ≤ V)
    (ha : 9*U*((k:ℝ)+1) ≤ V*(9*((k:ℝ)+1)-4*(U+1))) : price k t ≤ V := by
  rw [price,div_le_iff₀ (spare ht)]
  apply le_trans _ (ha.trans (mul_le_mul_of_nonneg_left (by linarith only [hu]) hv))
  exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (by positivity)

theorem odd_price (hp : p=4 ∨ p=5) (hk : 4 ≤ k) (hr : k ≤ 2*i+1)
    (bnd : Bool) : price k (costAt p k bnd) ≤ ((p:ℝ)-1)^2*((i:ℝ)+1)^2 := by
  have h : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have ha : (k:ℝ) ≤ 2*i+1 := by exact_mod_cast hr
  have hh : ((k:ℝ)+1)^2 ≤ 4*((i:ℝ)+1)^2 := by
    linarith only [pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+1 by positivity)
      (show (k:ℝ)+1 ≤ 2*((i:ℝ)+1) by linarith) 2]
  rcases hp with rfl|rfl
  · apply price_le (by unfold costAt; omega) (U:=2*(k:ℝ))
      (by exact_mod_cast (show costAt 4 k bnd ≤ 2*k by unfold costAt; omega)) (by positivity)
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)+5 by positivity),
      mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg ((k:ℝ)-1)),
      Nat.cast_nonneg (α:=ℝ) k]
  · apply price_le (by unfold costAt; omega) (U:=2*(k:ℝ)+1)
      (by exact_mod_cast (show costAt 5 k bnd ≤ 2*k+1 by unfold costAt; omega)) (by positivity)
    norm_num
    have hg : 9*(2*(k:ℝ)+1) ≤ 4*((k:ℝ)+1)^2 := by linarith only [h,sq_nonneg ((k:ℝ)-4)]
    linarith only [mul_le_mul_of_nonneg_right (hg.trans
      (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 4 by norm_num)))
      (show 0 ≤ (k:ℝ)+1 by positivity)]

end Third

end Patterns.Weighted.AxisFlow
