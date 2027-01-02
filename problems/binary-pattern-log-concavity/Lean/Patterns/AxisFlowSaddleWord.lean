import Patterns.AxisFlowSaddleRadius
import Patterns.AxisFlowOnlyShort

/-!
# The saddle point for every supported triple

For the shortest possible right neighbor the target
is still strictly greater than two. We keep the offset
of the chosen orientation in the target.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density Set

variable {P K p n k r s a b i j : ℕ} {c : Center} {x y z w v d t e q u g l : ℝ}

def SaddleAt (c : Center) (z x : ℝ) : Prop :=
  x ∈ Ioo (0:ℝ) 1 ∧ AxisPressure.speed c.p z x = ((usable c:ℝ)+1)/slotsAt c

theorem slots_pos (c : Center) : 0 < (slotsAt c:ℝ) :=
  Nat.cast_pos.mpr (c.hk.trans (slot_range c).1)

theorem saddle_length (hp : 2 ≤ c.p) (hz : 0 ≤ z) (h : AxisBand.Supported c z) :
    2*slotsAt c < usable c+1 := by
  have he := (c.support_fixed hz hp (c.k+1)).mp h.2.2
  cases hb : c.base <;> cases hs : c.start <;>
    simp [slotsAt,usable,rowShift,offset,hb,hs] at he ⊢ <;> omega

theorem saddle_word (hp : 3 ≤ c.p) (hz : 0 < z) (h : AxisBand.Supported c z) :
    ∃! x : ℝ, SaddleAt c z x := by
  refine saddle_radius hp hz ?_
  rw [lt_div_iff₀ (slots_pos c)]
  exact_mod_cast saddle_length (by omega : 2 ≤ c.p) hz.le h

theorem SaddleAt.balance (h : SaddleAt c z x) :
    AxisPressure.speed c.p z x*(slotsAt c:ℝ) = usable c+1 := by
  rw [h.2,div_mul_cancel₀ _ (slots_pos c).ne']

theorem SaddleAt.short (h : SaddleAt c z x) (hn : Below c)
    (hp : 55 ≤ c.p) (hk : 2 ≤ c.k) :
    AxisPressure.speed c.p z x ≤ 19/25*c.p := by
  have hr : 2 ≤ slotsAt c := hk.trans (slot_range c).1
  have hp' : (55:ℝ) ≤ c.p := by exact_mod_cast hp
  have hr' : (2:ℝ) ≤ slotsAt c := by exact_mod_cast hr
  have he : 4*(usable c:ℝ) < 3*((slotsAt c:ℝ)*c.p) :=
    by exact_mod_cast (show 4*usable c < 3*(slotsAt c*c.p) from hn)
  apply le_of_mul_le_mul_right _ (slots_pos c)
  rw [h.balance]
  linarith only [he,mul_le_mul hr' hp' (by norm_num) (slots_pos c).le]

end Patterns.Weighted.AxisFlow
