import Patterns.AxisFlowTransportFiveWeighted

/-!
# Three linear corrections from the slot counts

Express the original counts in terms of the remaining free order.
The last estimate uses s−2 at least two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_slot_first (hr : q+1 ≤ s) :
    ((s:ℝ)+q)*q ≤ 2*(s:ℝ)^2+2*0*s := by
  have he : (q:ℝ) ≤ s := by exact_mod_cast (by omega : q ≤ s)
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q)]

theorem five_slot_second (hr : q+1 ≤ s) :
    ((s:ℝ)+q)*q ≤ 2*((s-1:ℕ):ℝ)^2+2*(1/2)*((s-1:ℕ):ℝ) := by
  have he : (q:ℝ) ≤ ((s-1:ℕ):ℝ) := by exact_mod_cast (by omega : q ≤ s-1)
  have hh : (s:ℝ) = ((s-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : s=s-1+1)
  have hm := mul_le_mul_of_nonneg_right (show (s:ℝ)+q ≤ 2*((s-1:ℕ):ℝ)+1 by linarith)
    (Nat.cast_nonneg (α:=ℝ) q)
  linarith only [hm,mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*((s-1:ℕ):ℝ)+1 by positivity)]

theorem five_slot_third (hs : 4 ≤ s) (hr : q+1 ≤ s) :
    ((s:ℝ)+q)*q ≤ 2*((s-2:ℕ):ℝ)^2+2*(13/4)*((s-2:ℕ):ℝ) := by
  have he : (q:ℝ) ≤ ((s-2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : q ≤ s-2+1)
  have hh : (s:ℝ) = ((s-2:ℕ):ℝ)+2 := by exact_mod_cast (by omega : s=s-2+2)
  have hb : (2:ℝ) ≤ ((s-2:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ s-2)
  have hm := mul_le_mul_of_nonneg_right (show (s:ℝ)+q ≤ 2*((s-2:ℕ):ℝ)+3 by linarith)
    (Nat.cast_nonneg (α:=ℝ) q)
  linarith only [hm,hb,mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*((s-2:ℕ):ℝ)+3 by positivity)]

end Patterns.Weighted.AxisFlow
