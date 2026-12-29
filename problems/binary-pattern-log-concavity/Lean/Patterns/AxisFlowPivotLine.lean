import Patterns.AxisFlowPivotGap

/-!
# The affine reference when the lowest score is one

The intercept from the scaled pair estimate is strictly larger
than two thirds from score two onwards. This gives a sufficient
condition with no constraint on the word length or the weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_intercept (hk : 2 ≤ c.k) :
    2/3 < ((c.k:ℝ)+1)/((orderAt c:ℝ)+1) := by
  have hk' : (2:ℝ) ≤ c.k := by exact_mod_cast hk
  have hh : (orderAt c:ℝ) ≤ c.k+1 := by
    obtain ⟨hl,_,hu⟩ := slot_range c
    exact_mod_cast (by omega : orderAt c ≤ c.k+1)
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hk',hh]

theorem LiftPairs.strict {P : ℕ} (h : LiftPairs c A 0) (hp : 1 ≤ P) (hk : 2 ≤ c.k)
    (ha : 0 ≤ A) (hh : A ≤ Ray.rate P 1) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference P 1 z < c.gap z := by
  rw [reference_one hp hz,show scale 1 1 = 2/3 by norm_num [scale]]
  linarith only [h.gap ha le_rfl hz hi,score_intercept hk,mul_le_mul_of_nonneg_right hh hz]

theorem LiftPairs.second (h : LiftPairs c (1/3) 0) (hk : 2 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 2 1 z < c.gap z :=
  h.strict (by decide) hk (by norm_num) (by norm_num [Ray.rate]) hz hi

end Patterns.Weighted.AxisFlow
