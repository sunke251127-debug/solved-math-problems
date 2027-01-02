import Patterns.AxisFlowPathLineError

/-!
# Strict slack above the reference line

There are two diagonal costs. The exceptional four-slot row uses the sharper range of the short path.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton WideRow

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

def slack (A k u z : ℝ) :=
  A*(k+1)-A*(u+1)*(2/3-4*z/27)-u*z

theorem main_slack (hk : (4:ℝ) ≤ x) (hu : 0 ≤ u) (hz : 1 ≤ z)
    (ht : u ≤ x+3 ∨ u ≤ 2*x+1 ∧ 4 ≤ z) : 0 < slack 10 x u z := by
  unfold slack
  have hh : 0 ≤ 10*(u+1)*(4/27)-u := by linarith only [hu]
  rcases ht with h|⟨h,h'⟩
  · linarith only [hk,h,mul_le_mul_of_nonneg_right hz hh]
  linarith only [hk,h,mul_le_mul_of_nonneg_right h' hh]

theorem small_slack (hz : 1 ≤ z) (ht : u ≤ 6 ∨ u ≤ 7 ∧ 4 ≤ z) :
    0 < slack (32/5) 4 u z := by
  unfold slack
  have hh : 0 ≤ 32/5*(u+1)*(4/27)-u := by
    rcases ht with h|⟨h,_⟩ <;> linarith only [h]
  rcases ht with h|⟨h,h'⟩
  · linarith only [h,mul_le_mul_of_nonneg_right hz hh]
  linarith only [h,mul_le_mul_of_nonneg_right h' hh]

theorem calculate {M : ℝ} (ha : 0 < A) (hb : 0 < B) (hu : 0 ≤ u)
    (hm : 0 < slack A k u z) (hc : (u+1)*X ≤ u*M)
    (hf : -z*B^2 ≤ A*((k:ℝ)+1)*(B^2-M)) :
    2/3-4*z/27 < ((k:ℝ)+1)*(1-X/B^2) := by
  rw [show 1-X/B^2=(B^2-X)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne'],
    ← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ A*(u+1) by positivity)
  unfold slack at hm
  linarith only [mul_pos hm (sq_pos_of_pos hb),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ A*((k:ℝ)+1) by positivity),
    mul_le_mul_of_nonneg_left hf hu]

end PathLine

end Patterns.Weighted.AxisFlow
