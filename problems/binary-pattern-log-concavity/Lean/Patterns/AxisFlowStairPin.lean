import Patterns.AxisFlowStairDecay

/-!
# First differences of anchored minors

Anchor the determinant at b+1. Its last difference
before the anchor equals its value at b. Compare
other differences with this one by the ratio order
for the first differences of the original row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

def pin (f : ℕ → ℝ) (b a : ℕ) :=
  f (a+1)*f (b+1) - f a*f (b+1+1)

theorem pin_at (f : ℕ → ℝ) (b : ℕ) : pin f b (b+1) = 0 := by
  unfold pin
  ring

theorem Stair.pin_nn (hf : Stair f) (b : ℕ) : 0 ≤ pin f b b :=
  sub_nonneg.mpr (hf.cross (Nat.le_succ _))

theorem Fast.pin_flat (hf : Fast p f) (hz : dropOne f b = 0) (a : ℕ) :
    pin f b a = 0 := by
  have hh := congrArg (fun x : ℝ => (p:ℝ)*x) hz
  unfold dropOne at hh
  have he : f (b+1) = 0 := by linarith only [hh,hf.row.pace b,hf.row.nn (b+1)]
  have ht : f (b+1+1) = 0 := by linarith only [he,hf.row.down (b+1),hf.row.nn (b+1+1)]
  rw [pin,he,ht,mul_zero,mul_zero,sub_self]

theorem Fast.pin_before (hf : Fast p f) (h : a ≤ b) :
    (2*(p:ℝ)+b-a)*pin f b b ≤ 2*p*(pin f b a-pin f b (a+1)) := by
  rcases (hf.grad.nn b).eq_or_lt with ht|ht
  · simp [hf.pin_flat ht.symm]
  have he : dropOne f a*pin f b b ≤ dropOne f b*(pin f b a-pin f b (a+1)) := by
    have hh := mul_le_mul_of_nonneg_right (hf.grad.cross h) (hf.row.nn (b+1))
    unfold pin dropOne
    unfold dropOne at hh
    linarith only [hh]
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(p:ℝ)),
    mul_le_mul_of_nonneg_right (hf.grad.before h) (hf.row.toStair.pin_nn b)]

theorem Fast.pin_after (hf : Fast p f) (h : b ≤ a) (hu : a ≤ b+p) :
    2*(p:ℝ)*(pin f b a-pin f b (a+1)) ≤ (2*(p:ℝ)+b-a)*pin f b b := by
  rcases (hf.grad.nn b).eq_or_lt with ht|ht
  · simp [hf.pin_flat ht.symm]
  have he : dropOne f b*(pin f b a-pin f b (a+1)) ≤ dropOne f a*pin f b b := by
    have hh := mul_le_mul_of_nonneg_right (hf.grad.cross h) (hf.row.nn (b+1))
    unfold pin dropOne
    unfold dropOne at hh
    linarith only [hh]
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(p:ℝ)),
    mul_le_mul_of_nonneg_right (hf.grad.after h hu) (hf.row.toStair.pin_nn b)]

end Patterns.Weighted.AxisFlow
