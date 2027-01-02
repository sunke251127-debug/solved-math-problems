import Patterns.AxisFlowSixSpreadCredit

/-!
# Returning from the polynomial to the pair inequality

The normalized polynomial supplies both the previous-hit payment and the signed correction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem factor_pos (early : Bool) (hs : 1 ≤ s) (hq : 1 ≤ q) (hd : 1 ≤ d) (t : ℕ) :
    0 < SixCheck.factor early s q d t := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hh : 0 < (s:ℝ)+q-1 :=
    sub_pos.mpr (by exact_mod_cast (by omega : 1 < s+q))
  cases early <;> simp only [SixCheck.factor,SixCheck.up,SixCheck.down,
    Bool.false_eq_true,if_false,if_true] <;> positivity

theorem from_form (early : Bool) (hs : 1 ≤ s) (hk : k ≤ s) (hu : s ≤ k+1)
    (hj : j ≤ k+1) (hq : 1 ≤ q) (hd : 1 ≤ d) (hr : q+1 ≤ s)
    (ht : early → t+4*d ≤ s+q) (hl : 0 ≤ L) (hv : L ≤ (t:ℝ)+2*d+1)
    (he : s+1=q+2*(j+d)+e) (h : 0 ≤ SixCheck.form early (q:ℝ) j d t e) :
    let Y := SixCheck.factor early s q d t
    25/24*(Y-1)^2 ≤ limit k s q (q+(j+d)) t (j+d) j L*Y := by
  have hy := factor_pos early hs hq hd t
  have h₁ := base_lower early hs hk hj hq hr (by intro h; have := ht h; omega : early → t+4 ≤ s+q) d
  have h₂ := gain early hs hu hd hl hv j
  have h₃ := SixCheck.from_sign early
    (by exact_mod_cast (by omega : 0 < s) : 0 < (s:ℝ))
    (by exact_mod_cast (by omega : 0 < q) : 0 < (q:ℝ))
    (Nat.cast_nonneg (α:=ℝ) j) (by exact_mod_cast hd : (1:ℝ) ≤ d)
    (Nat.cast_nonneg (α:=ℝ) t) (by exact_mod_cast (by omega : j < s+2))
    (e:=e) (by linarith only [show (s:ℝ)+1=q+2*(j+d)+e by exact_mod_cast he]) h
  refine h₃.trans (mul_le_mul_of_nonneg_right ?_ hy.le)
  rw [limit,show ((j+d:ℕ):ℝ)-j=(d:ℝ) by push_cast; ring]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (d:ℝ)),h₂]

end SixSpread

end Patterns.Weighted.AxisFlow
