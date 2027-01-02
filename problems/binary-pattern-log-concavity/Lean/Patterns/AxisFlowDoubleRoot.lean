import Patterns.AxisFlowDoubleRecurrence

/-!
# The positive root for the two-letter recurrence

The coefficient e is the reciprocal distance between
the two roots. It will also be the slope in the
affine bounds for all the higher moments.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

structure DoubleRoot (z t e : ℝ) : Prop where
  nonneg : 0 ≤ z
  lower : 1 ≤ t
  upper : t ≤ 1100
  square : t^2 = t+z
  pos : 0 < e
  unit : e ≤ 1
  pair : (2*t-1)*e = 1

theorem double_root (hz : 0 ≤ z) (ht : z ≤ 1187800) : ∃ t e, DoubleRoot z t e := by
  let d := Real.sqrt (1+4*z)
  have h₀ : 0 ≤ d := Real.sqrt_nonneg _
  have hh : d^2 = 1+4*z := Real.sq_sqrt (by positivity)
  have hl : 1 ≤ d := by nlinarith only [h₀,hz,hh]
  have hu : d ≤ 2199 := by nlinarith only [ht,hh]
  have hd : 0 < d := zero_lt_one.trans_le hl
  refine ⟨(1+d)/2,1/d,hz,by linarith,by linarith,?_,by positivity,
    (div_le_one hd).mpr hl,?_⟩
  · linarith only [hh]
  rw [show 2*((1+d)/2)-1=d by ring,mul_one_div,div_self hd.ne']

def doubleScale (t e : ℝ) (r : ℕ) := e*t^(r+1)

theorem DoubleRoot.scale (h : DoubleRoot z t e) (r : ℕ) : 0 < doubleScale t e r :=
  mul_pos h.pos (pow_pos (zero_lt_one.trans_le h.lower) _)

theorem DoubleRoot.ratio (h : DoubleRoot z t e) (r : ℕ) :
    doubleScale t e (r+1) = t*doubleScale t e r := by
  unfold doubleScale
  rw [pow_succ t (r+1)]
  ring

end Patterns.Weighted.AxisFlow
