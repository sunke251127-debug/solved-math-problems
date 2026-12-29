import Patterns.AxisFlowSixSpreadLower

/-!
# A uniform weight for all pairs with the same sum

The upper bound on the mean position supplies the correction. The shorter multiplier in the late range also handles a negative correction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem credit_lower (hs : 1 ≤ s) (hu : s ≤ k+1) (hd : 1 ≤ d) (hl : 0 ≤ L)
    (hv : L ≤ (t:ℝ)+2*d+1) (j : ℕ) :
    SixCheck.correction s j d t ≤ credit k L/(((j+d:ℕ):ℝ)+j) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hh : 7/((t:ℝ)+2*d+31) ≤ 7/(L+30) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hv])
  have he : 3/(2*((k:ℝ)+1)) ≤ 3/(2*(s:ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith only [show (s:ℝ) ≤ k+1 by exact_mod_cast hu])
  have hm : 7/((t:ℝ)+2*d+31)-3/(2*(s:ℝ)) ≤ credit k L :=
    (sub_le_sub hh he).trans (le_max_right _ _)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hm (by positivity))
  rw [SixCheck.correction,Nat.cast_add]
  field_simp
  ring

theorem gain (early : Bool) (hs : 1 ≤ s) (hu : s ≤ k+1) (hd : 1 ≤ d) (hl : 0 ≤ L)
    (hv : L ≤ (t:ℝ)+2*d+1) (j : ℕ) :
    (d:ℝ)*SixCheck.keep early d*SixCheck.correction s j d t ≤
      (d:ℝ)^2*(credit k L/(((j+d:ℕ):ℝ)+j)) := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 0 ≤ SixCheck.keep early d := by
    cases early <;> simp [SixCheck.keep,hh]
  have h₂ : SixCheck.keep early d ≤ d := by
    cases early <;> simp [SixCheck.keep]
  have he := credit_lower hs hu hd hl hv j
  have hy := div_nonneg (credit_nn k L) (show 0 ≤ ((j+d:ℕ):ℝ)+j by positivity)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (d:ℝ)*SixCheck.keep early d by positivity),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hy)]

end SixSpread

end Patterns.Weighted.AxisFlow
