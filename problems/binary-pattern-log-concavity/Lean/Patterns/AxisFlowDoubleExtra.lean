import Patterns.AxisFlowDoubleEstimate

/-!
# A one-step bound for the optional boundary term

The optional contribution changes the scale by a
factor t while removing one power of the rate. Its
relative size stays below a billionth.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem DoubleRoot.extra (h : DoubleRoot z t e) (hk : 1000000000000000000 ≤ k)
    (hj : j+1 ≤ 100004) (r : ℕ) :
    doubleTarget t e k (r+1) j ≤ (1/1000000000)*doubleTarget t e k r (j+1) := by
  have hl : (1000000000000000000:ℝ) ≤ doubleRate k e :=
    (by exact_mod_cast hk : (1000000000000000000:ℝ) ≤ k).trans (h.rate k)
  have hh : (j:ℝ)+1 ≤ 100004 := by exact_mod_cast hj
  have hm : t*((j:ℝ)+1) ≤ (1/1000000000)*doubleRate k e := by
    linarith only [hl,hh,mul_le_mul_of_nonneg_right h.upper
      (show 0 ≤ (j:ℝ)+1 by positivity)]
  have he : doubleRate k e*doubleTarget t e k (r+1) j =
      t*((j:ℝ)+1)*doubleTarget t e k r (j+1) := by
    rw [doubleTarget,doubleTarget,h.ratio]
    linear_combination -t*doubleScale t e r*poisson_step (doubleRate k e) j
  apply le_of_mul_le_mul_left _ (show 0 < doubleRate k e by linarith only [hl])
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hm (h.target k r (j+1))]

end Patterns.Weighted.AxisFlow
