import Patterns.AxisFlowFirstRadius
import Patterns.FiniteAxisSupport

/-!
# A saddle point for every supported triple of rows

At width one the lower bound on the word length has
to retain the orientation shifts. In particular the
case of one extra slot and one lost letter uses the
exact support of the upper neighbor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem first_length (hp : c.p=1) (hz : 0 ≤ z) (h : AxisBand.Supported c z) :
    3*slotsAt c < 2*(usable c+1) := by
  let w := c.atWeight 1 zero_le_one
  have hw := (w.weighted_three_support hp c.n (c.k+1) c.hn (by omega)).mp
    ((c.row_transfer _ hz one_pos).2 h.2.2)
  cases hb : c.base <;> cases hs : c.start <;>
    norm_num [w,Center.atWeight,Family.index,Family.offset,Family.model,
      slotsAt,usable,rowShift,offset,hb,hs] at hw ⊢ <;> omega

theorem full_radius (hz : 0 < z) (h : AxisBand.Supported c z) :
    ∃! x, SaddleAt c z x := by
  by_cases hp : 3 ≤ c.p
  · exact saddle_word hp hz h
  have hn : 1 ≤ c.p := c.hp
  apply first_radius (y:=((usable c:ℝ)+1)/slotsAt c) (by omega : c.p=1 ∨ c.p=2) hz
  rw [lt_div_iff₀ (slots_pos c),initialSpeed]
  split
  · rename_i hh
    have hl : 3*(slotsAt c:ℝ) < 2*((usable c:ℝ)+1) := by
      exact_mod_cast first_length hh hz.le h
    linarith only [hl]
  exact_mod_cast saddle_length (by omega : 2 ≤ c.p) hz.le h

end Patterns.Weighted.AxisFlow
