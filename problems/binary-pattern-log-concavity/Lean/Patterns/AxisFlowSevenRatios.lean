import Patterns.AxisFlowSevenCosts

/-!
# Keeping the factor due to placement of neighboring marks

Replace the number of marked parts by the upper bound
coming from the total number of parts. Keep the correction
from the saved position when the separation is one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem unit_ratio (hs : q+1 ≤ s) (t : ℕ) :
    (q:ℝ)/(q+1)*((((t:ℝ)+5)*(t+6)*pace s)/(((t:ℝ)+1)*(t+2))) ≤
      unitLead ((s:ℝ)+q) t := by
  have h : (q:ℝ)+1 ≤ s := by exact_mod_cast hs
  let X : ℝ := (s:ℝ)+q
  have hx : 0 ≤ X := by unfold X; positivity
  have hu : 0 ≤ X-1 := by unfold X; linarith only [h,Nat.cast_nonneg (α:=ℝ) q]
  have ha : (q:ℝ)/(q+1) ≤ (X-1)/(X+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold X
    linarith only [h]
  have hb : pace s ≤ (2*X+10)/(2*X+9) := by
    rw [pace,div_le_div_iff₀ (by positivity) (by positivity)]
    unfold X
    linarith only [h]
  have hc := mul_le_mul ha hb (pace_pos s).le (by positivity)
  have hh := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ ((t:ℝ)+5)*(t+6)/(((t:ℝ)+1)*(t+2)) by positivity)
  change _ ≤ unitLead X t
  rw [unitLead]
  convert hh using 1 <;> field_simp

theorem late_ratio (hq : 1 ≤ q) (hs : q+1 ≤ s) (d t : ℕ) :
    (q:ℝ)/(q+d)*moveFactor t ((((7:ℕ):ℝ)-2)*d) ≤
      lateLead ((s:ℝ)+q) t d := by
  have h : (q:ℝ)+1 ≤ s := by exact_mod_cast hs
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  let X : ℝ := (s:ℝ)+q
  have hx : 0 < X-1 := by unfold X; linarith only [h,hq']
  have ha : (q:ℝ)/(q+d) ≤ 5*(X-1)/(5*(X-1)+2*(5*d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold X
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) d)]
  have hh := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ moveFactor t (5*d) by unfold moveFactor; positivity)
  change _ ≤ lateLead X t d
  rw [show (((7:ℕ):ℝ)-2)=5 by norm_num]
  refine hh.trans_eq ?_
  rw [lateLead,moveFactor]
  field_simp

end Seven

end Patterns.Weighted.AxisFlow
