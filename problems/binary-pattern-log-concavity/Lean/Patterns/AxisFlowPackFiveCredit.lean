import Patterns.AxisFlowPackFiveCost

/-!
# Bounding the fee and the variance correction

The smaller endpoint controls the fee. The larger endpoint
controls the credit. A negative lower bound for the latter is
also valid because the actual credit is truncated at zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {k s : ℕ} {d t L j : ℝ}

theorem fee_upper (hd : 0 ≤ d) (ht : 0 ≤ t) (hl : 2*t+3*d ≤ 2*L) :
    1+fiveFee L ≤ fee d t := by
  have hp : 0 ≤ L := by linarith only [hd,ht,hl]
  rw [fiveFee,fee,show (2*(2*t+3*d)+337)/(2*(2*t+3*d)+288) =
    1+49/(2*(2*t+3*d)+288) by field_simp; ring]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hl]

theorem credit_lower (hs : 0 < (s:ℝ)) (hu : s ≤ k+1)
    (hd : 0 < d) (ht : 0 ≤ t) (hj : 0 ≤ j)
    (hl : 0 ≤ L) (hv : 2*L ≤ 2*t+3*d+2) :
    credit s j d t ≤ fiveCredit k L/(j+d+j) := by
  have h₁ : 14/(2*t+3*d+34) ≤ 7/(L+16) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hv]
  have h₂ : 2/((k:ℝ)+1) ≤ 2/(s:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hs (by exact_mod_cast hu)
  have he := (sub_le_sub h₁ h₂).trans (le_max_right 0 _)
  have hh := div_le_div_of_nonneg_right he (show 0 ≤ j+d+j by positivity)
  rw [credit,fiveCredit]
  apply le_of_eq_of_le _ hh
  field_simp
  ring

end FiveCheck
end Patterns.Weighted.AxisFlow
