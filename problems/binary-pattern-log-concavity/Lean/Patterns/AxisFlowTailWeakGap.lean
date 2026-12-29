import Patterns.AxisFlowTailWeak

/-!
# Widths two and three at large scores

At score ten thousand or higher the loss is
at most one thousandth of the activity. The
estimate holds for all nonnegative activities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem weak_gap (hp : 2 ≤ c.p) (hz : 0 ≤ z) (h : RegularPairs c.p z)
    (hi : 0 < c.row z c.k) :
    -(4*((c.k:ℝ)+1)*z) ≤ (c.k:ℝ)^2*c.gap z := by
  have hh : -(4*z*c.row z c.k^2) ≤ (c.k:ℝ)^2*
      (c.row z c.k^2-c.row z (c.k-1)*c.row z (c.k+1)) :=
    weak_words (c.atWeight z hz) hp h c.hk c.hn
  have he : c.gap z*c.row z c.k^2 = ((c.k:ℝ)+1)*
      (c.row z c.k^2-c.row z (c.k-1)*c.row z (c.k+1)) := by
    rw [Center.gap,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hi)
  rw [mul_assoc _ (c.gap z),he]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (c.k:ℝ)+1 by positivity)]

theorem weak_short (hp : c.p=2 ∨ c.p=3) (hk : 10000 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(z/1000) ≤ c.gap z := by
  have hh := weak_gap (by omega : 2 ≤ c.p) hz (regular_pairs hp hz) hi
  have hk' : (10000:ℝ) ≤ c.k := by exact_mod_cast hk
  have hu : 4000*((c.k:ℝ)+1) ≤ (c.k:ℝ)^2 := by
    linarith only [hk',mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg c.k)]
  have hn : 0 < c.k := c.hk
  apply le_of_mul_le_mul_left _ (show 0 < (c.k:ℝ)^2 by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right hu hz]

end Patterns.Weighted.AxisFlow
