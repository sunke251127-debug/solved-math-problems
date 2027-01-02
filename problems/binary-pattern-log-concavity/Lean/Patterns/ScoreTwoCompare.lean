import Patterns.ScoreTwoRows
import Patterns.FiniteAxisFib

/-!
# What is required of a putative score-two obstruction?

At every possible contact or failure the upper neighbor is present.
The smallest length at which this can happen depends only on the
base direction and on whether the extra pattern has length three.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open Axis FiniteAxis Low

variable {Z : ℝ} (w : Family Z) {P K : ℕ} {z : ℝ} {c : Center}

def least (base : Bool) (p : ℕ) : ℕ :=
  (if p = 1 then 5 else 6) + (if base then 1 else 0)

theorem length_le (hz : 0 ≤ z) (hi : 0 < c.row z 3) : least c.base c.p ≤ c.n := by
  unfold least
  by_cases hp : c.p = 1
  · let u := c.atWeight 1 zero_le_one
    have h := (u.weighted_three_support hp c.n 3 c.hn (by decide)).mp
      ((c.row_transfer 3 hz one_pos).2 hi)
    rw [if_pos hp]
    cases hb : c.base <;> cases hu : c.start <;>
      norm_num [u,Center.atWeight,Family.index,Family.offset,Family.model,hb,hu] at h ⊢ <;> omega
  have := c.hp
  change 1 ≤ c.p at this
  rw [if_neg hp]
  exact (c.support_fixed hz (by omega) 3).mp hi

theorem flat (n : ℕ) (hi : 0 < w.words n 2)
    (h : 0 < constant (w.words n 1) (w.words n 2) (w.words n 3)) :
    scale 1 2 < w.gap false n 2 := by
  unfold constant at h
  norm_num [scale,Family.gap]
  field_simp
  linarith only [h]

theorem odd (n : ℕ) (hi : 0 < w.words n 2)
    (h : 0 < adjusted (↑(w.a+w.b):ℝ) w.z (w.words n 1) (w.words n 2) (w.words n 3)) :
    oddGap 3 (w.z / (↑(w.a+w.b):ℝ)^2) < w.gap false n 2 := by
  have hp : (0:ℝ) < ↑(w.a+w.b) := by exact_mod_cast w.hp
  have hz := w.hz
  unfold adjusted at h
  rw [oddGap,IntPoly.loss_eq w.hp]
  have hf : IntPoly.value w.z (IntPoly.fib (w.a+w.b) 3) =
      (↑(w.a+w.b):ℝ)^3+2*↑(w.a+w.b)*w.z := by
    norm_num [IntPoly.fib,IntPoly.add,IntPoly.times,IntPoly.value]
    ring
  rw [hf]
  push_cast at h hp
  norm_num [scale,Family.gap]
  field_simp
  linarith only [h]

theorem below_gap (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : P ≤ w.a+w.b) (hr : K ≤ 2)
    (n : ℕ) (hi : 0 < w.words n 2) (h : 0 < comparison w n) :
    reference P K w.z < w.gap false n 2 := by
  unfold comparison at h
  split at h
  · exact (le_odd hp hk w.hz hl (show K ≤ 3 by omega) (by decide)).trans_lt
      (odd w n hi h)
  exact (le_flat hr _ _).trans_lt (flat w n hi h)

end Patterns.Weighted.ScoreTwo
