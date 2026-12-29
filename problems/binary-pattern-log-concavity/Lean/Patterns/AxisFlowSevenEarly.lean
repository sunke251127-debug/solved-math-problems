import Patterns.AxisFlowSevenRatios

/-!
# Combining placement with the accumulated early gain

The comparison uses both the initial and final counts. Their
difference is determined by the number of pairs of gates added.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem early_ratio (hq : 1 ≤ q) (hs : q+1 ≤ s) (d t : ℕ) :
    (q:ℝ)/(q+d)*
      ((((t:ℝ)+5*d+1)*(t+5*d+2)*(2*((s:ℝ)+((q-1:ℕ):ℝ)+2*d)))/
        (((t:ℝ)+1)*(t+2)*(2*((s:ℝ)+((q-1:ℕ):ℝ)+2*d)+3*d))) ≤
      earlyLead ((s:ℝ)+q) t d := by
  have h : (q:ℝ)+1 ≤ s := by exact_mod_cast hs
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  let X : ℝ := (s:ℝ)+q
  let Y : ℝ := (s:ℝ)+((q-1:ℕ):ℝ)+2*d
  have hx : 0 < X := by unfold X; positivity
  have hy : Y=X-1+2*d := by
    unfold X Y
    rw [Nat.cast_sub hq,Nat.cast_one]
    ring
  have hu : 0 < Y := by rw [hy]; unfold X; linarith only [h,hq',Nat.cast_nonneg (α:=ℝ) d]
  have hv : 2*(q:ℝ)+1 ≤ X := by unfold X; linarith only [h]
  have hw : (q:ℝ)*Y ≤ (X+1)*(q+d) := by
    rw [hy]
    linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) d),
      Nat.cast_nonneg (α:=ℝ) d,hq']
  have hz : 7*(q:ℝ)*Y ≤ (X+1)*(2*Y+3*(q+d)) := by
    linarith only [hw,mul_le_mul_of_nonneg_right hv hu.le,hu]
  have ha : (q:ℝ)/(q+d)*(2*Y/(2*Y+3*d)) ≤ 10*(X+1)/(10*(X+1)+7*(5*d)) := by
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α:=ℝ) d)]
  have hh := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ ((t:ℝ)+5*d+1)*(t+5*d+2)/(((t:ℝ)+1)*(t+2)) by positivity)
  change (q:ℝ)/(q+d)*((((t:ℝ)+5*d+1)*(t+5*d+2)*(2*Y))/
    (((t:ℝ)+1)*(t+2)*(2*Y+3*d))) ≤ earlyLead X t d
  rw [earlyLead]
  convert hh using 1 <;> field_simp

end Seven

end Patterns.Weighted.AxisFlow
