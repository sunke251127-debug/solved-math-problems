import Patterns.ThirdBox

/-!
# Strict dominance at the same length

Direction III at p = 1 may fail at length 10, 11 or 12. At all
lengths from 10 on and activities at least one, direction IV at
the same parameter and length has strictly smaller gap.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Adjacent
open CoefficientBox CoefficientBox.B Track

def cross (i u : B) :=
  let a := pair (10+i) (9+i) (8+i) u
  let b := trip (10+i) (9+i) (8+i) (7+i) u
  let c := B.quart (10+i) (9+i) (8+i) (7+i) (6+i) u
  lo desc (i+2) u * hi desc (i+2) u * (b*b) -
    a*c*(mid desc (i+2) u * mid desc (i+2) u)

theorem cross_eval (x y z : ℝ) (i u : B) :
    value x y z (cross i u) =
      362880^4*(desc.entries (value x y z i+2) (value x y z u)).step
        (asc.entries (value x y z i) (value x y z u)) := by
  simp only [cross,value_sub,value_mul,lo_eval (d := desc) rfl,hi_eval (d := desc) rfl,
    mid_eval (d := desc) rfl,eval_pair,eval_trip,eval_quart,value_add,Triple.step]
  repeat rw [value_num]
  norm_num [show ∀ r s, asc.entries r s =
    Triple.basic (10+r) (9+r) (8+r) (7+r) (6+r) s from fun _ _ => rfl,Triple.basic]
  ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem cross_pos {x z : ℝ} (hx : 0 ≤ x) (hz : 1 ≤ z) :
    0 < (desc.entries (x+2) z).step (asc.entries x z) := by
  have h := B.sound _ _ _ (cross X (1+Z)) (by decide +kernel) hx (le_refl 0) (sub_nonneg.mpr hz)
  rw [cross_eval,value_X,value_add,value_num,Nat.cast_one,value_Z,show 1+(z-1)=z by ring] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem dominates {z : ℝ} (hz : 1 ≤ z) (i : ℕ) :
    desc.G z (i+2) < asc.G z i := by
  have hp := zero_lt_one.trans_le hz
  apply (Triple.signs (desc.mid_pos hp (i+2)) (asc.mid_pos hp i)).1.mpr
  push_cast
  exact cross_pos (by positivity) hz

end Patterns.Weighted.ScoreThree.Adjacent
