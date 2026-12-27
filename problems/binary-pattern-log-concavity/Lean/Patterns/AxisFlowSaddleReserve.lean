import Patterns.AxisFlowSaddleCount

/-!
# A density slightly below one minus the radius

The correction is proportional to the radius.
Its logarithmic cost is at most one fifth of the
cost of the radius itself.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

def reservedStep (x : ℝ) := (1-x)*(1-x/5)

theorem reserved_range (hx : 0 < x) (hu : x < 1) :
    0 < reservedStep x ∧ reservedStep x < 1 := by
  have hh : 0 < 1-x/5 := by linarith only [hu]
  unfold reservedStep
  exact ⟨mul_pos (sub_pos.mpr hu) hh,
    (mul_le_of_le_one_right (sub_pos.mpr hu).le (by linarith only [hx])).trans_lt
      (by linarith only [hx])⟩

theorem reserved_count (hx : 0 < x) (hu : x < 1) (hw : 278 ≤ w)
    (hn : 2*w+53 ≤ y) (he : y*(1-x) ≤ 2*w+3) :
    y*reservedStep x ≤ 2*w-2 := by
  have hl : 25 ≤ (2*w+3)*x := by
    rcases le_total x (1/2) with ht|ht
    · linarith only [he,ht,mul_le_mul_of_nonneg_right hn (sub_pos.mpr hu).le]
    linarith only [hw,mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*w+3 by linarith only [hw])]
  unfold reservedStep
  linarith only [hl,mul_le_mul_of_nonneg_right he (show 0 ≤ 1-x/5 by linarith only [hu])]

theorem reserved_log (hx : 0 < x) (hu : x < 1) :
    Real.log (1-reservedStep x) ≤ 4/5*Real.log x := by
  have hp : 0 < 1+(1-x)/5 := by linarith only [hu]
  rw [show 1-reservedStep x = x*(1+(1-x)/5) by unfold reservedStep; ring,
    Real.log_mul hx.ne' hp.ne']
  linarith only [Real.log_le_sub_one_of_pos hx,Real.log_le_sub_one_of_pos hp]

theorem reserved_width (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1)
    (hl : 10 ≤ -(p:ℝ)*Real.log x) : 2 ≤ (p:ℝ)*reservedStep x := by
  have hp' : (55:ℝ) ≤ p := by exact_mod_cast hp
  have he : 3 ≤ (p:ℝ)*(1-x) := by
    rcases le_total x (1/2) with ht|ht
    · linarith only [hp',mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) p)]
    have hr := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hr
    have hh := mul_le_mul_of_nonneg_right hr hx.le
    rw [sub_mul,inv_mul_cancel₀ hx.ne'] at hh
    linarith only [mul_le_mul_of_nonneg_right hl hx.le,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) p),ht]
  unfold reservedStep
  linarith only [hu,mul_le_mul_of_nonneg_right he (show 0 ≤ 1-x/5 by linarith only [hu])]

end Patterns.Weighted.AxisFlow
