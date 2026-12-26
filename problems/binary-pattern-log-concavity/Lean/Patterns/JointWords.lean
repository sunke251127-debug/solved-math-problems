import Patterns.JointRows
import Patterns.AxisClosed

/-!
# Extending counts to inverse length zero

An Axis.Center supplies the orientation, split and score. The
variable n replaces its original length throughout this module.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Eventual Filter Topology

variable (c : Center)

def degreeShift : ℕ := if c.base && c.start then 1 else 0
def rowShift : ℕ := if c.base && !c.start then 1 else 0
def offset : ℕ := if c.base = c.start then 0 else 1
def boundary : ℕ := if c.base = c.start then 0 else 1

def countForm (k : ℕ) : Form :=
  table c.p (boundary c) (k+degreeShift c) (k+rowShift c) (offset c)

def lengthBound : ℕ := 1 + offset c + (c.k+1+rowShift c)*c.p

def counts (z : ℝ) (n k : ℕ) :=
  count c.base c.start (c.a+1) (c.b+1) z n k

def trial (z : ℝ) (n : ℕ) :=
  ((c.k:ℝ)+1)*(1-counts c z n (c.k-1)*counts c z n (c.k+1)/counts c z n c.k^2)

variable {z : ℝ}

theorem count_eval (hz : 0 ≤ z) (k n : ℕ) (hk : k ≤ c.k+1) (hn : lengthBound c ≤ n) :
    atPair z (1/n) (countForm c k) = unitScale (k+degreeShift c) n * counts c z n k := by
  let w := c.atWeight z hz
  have hb : w.model.boundary = boundary c := by
    by_cases h : c.base = c.start <;> simp [w,Family.model,Center.atWeight,boundary,h]
  have h := Nat.mul_le_mul_right c.p (Nat.add_le_add_right hk (rowShift c))
  unfold lengthBound at hn
  change atPair w.model.z _ _ = _ * w.words n k
  rw [countForm, table_eval (p:=c.p) w.model hb _ _ _ _ (by omega) (by omega),
    w.words_eq_entry n k (by omega)]
  rfl

theorem count_origin (hz : 0 ≤ z) (k : ℕ) :
    atPair z 0 (countForm c k) = mass (c.atWeight z hz).model (k+rowShift c) := by
  let w := c.atWeight z hz
  have hb : w.model.boundary = boundary c := by
    by_cases h : c.base = c.start <;> simp [w,Family.model,Center.atWeight,boundary,h]
  have hp : w.model.p = c.p := by simp [w,Family.model,Center.atWeight,Center.p]
  exact table_limit w.model hb hp _ _ _

theorem count_pos (hz : 0 ≤ z) (k : ℕ) : 0 < atPair z 0 (countForm c k) := by
  rw [count_origin c hz]
  exact mass_pos _ _

theorem count_support {n : ℕ} (hz : 0 ≤ z) (hn : lengthBound c ≤ n)
    (h : 0 < atPair z (1/n) (countForm c c.k)) :
    0 < counts c z n c.k := by
  rw [count_eval c hz _ n (by omega) hn] at h
  exact pos_of_mul_pos_right h (by unfold unitScale; positivity)

theorem trial_limit (hz : 0 ≤ z) :
    let w := c.atWeight z hz
    Tendsto (trial c z) atTop (𝓝 (column w.model (w.correction false) c.k)) :=
  (c.atWeight z hz).gap_tendsto false c.k c.hk

end Patterns.Weighted.Joint
