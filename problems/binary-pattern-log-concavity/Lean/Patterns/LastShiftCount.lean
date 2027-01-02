import Patterns.LastShiftRow
import Patterns.JointGap
import Patterns.FiniteAxisDifference

/-!
# Literal counts at the last shift in orientation IV

The monomial with maximal displacement is unique, so the correction
at this length is a single unit with the sign given by parity.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Axis Joint Eventual

variable {c : Center} {z : ℝ} {n k : ℕ}

def extended (c : Center) (z : ℝ) (n k : ℕ) : ℝ :=
  atPair z (1/n) (normalized c k) * (n:ℝ)^(k+degreeShift c)

private theorem undo (hn : 1 ≤ n) {v : ℝ}
    (he : atPair z (1/n) (countForm c k) = unitScale (k+degreeShift c) n * v) :
    extended c z n k = v := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [extended,normalized_eval,he,unitScale]
  have h : (((k+degreeShift c).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem exact_count (hz : 0 ≤ z) (hn : 1 ≤ n)
    (he : offset c + (k+rowShift c)*c.p ≤ n) :
    extended c z n k = counts c z n k := by
  let w := c.atWeight z hz
  have hb : w.model.boundary = boundary c := by
    by_cases h : c.base = c.start <;> simp [w,Family.model,Center.atWeight,boundary,h]
  apply undo hn
  change atPair w.model.z _ _ = _ * w.words n k
  rw [countForm,table_eval w.model hb _ _ _ _ hn he,w.words_eq_entry n k hn]
  rfl

theorem last_count (hz : 0 ≤ z) (hn : 1 ≤ n)
    (he : offset c + (k+rowShift c)*c.p = n+1) :
    extended c z n k = counts c z n k + (-1)^(k+degreeShift c) := by
  let w := c.atWeight z hz
  have hb : w.model.boundary = boundary c := by
    by_cases h : c.base = c.start <;> simp [w,Family.model,Center.atWeight,boundary,h]
  apply undo hn
  change atPair w.model.z _ _ = _ * (w.words n k + _)
  rw [countForm,table_step (p:=c.p) w.model hb c.hp _ hn he,w.words_eq_entry n k hn]
  rfl

theorem before_degree (hz : 0 ≤ z) (hn : 1 ≤ n) (he : n < k+degreeShift c) :
    counts c z n k = 0 := by
  let w := c.atWeight z hz
  change w.words n k = 0
  rw [w.words_eq_entry n k hn,entry]
  exact FiniteAxis.row_empty w.model c.hp _ _ _ _
    (he.trans_le (show k+degreeShift c ≤ offset c+(k+degreeShift c)+(k+rowShift c)/2 by omega))

theorem exact_iv (hz : 0 ≤ z) (hn : 1 ≤ n)
    (hb : c.base = true) (hs : c.start = true) (he : k*c.p ≤ n) :
    extended c z n k = counts c z n k :=
  exact_count hz hn (by simpa [offset,rowShift,hb,hs] using he)

theorem last_iv (hz : 0 ≤ z) (hn : 1 ≤ n)
    (hb : c.base = true) (hs : c.start = true) (he : k*c.p = n+1) :
    extended c z n k = counts c z n k + (-1)^(k+1) := by
  have hl : offset c + (k+rowShift c)*c.p = n+1 := by
    simpa [offset,rowShift,hb,hs] using he
  rw [last_count hz hn hl,show degreeShift c = 1 by simp [degreeShift,hb,hs]]

end Patterns.Weighted.LastShift
