import Patterns.ExcessBoundary
import Patterns.AxisCenter

/-!
# Connecting the excess expansion to binary strings

The choice e records the boundary correction. R and S count the
unmodified row and degree steps. Neither depends on the split of
the extra pattern into its two runs.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Axis Joint

variable {c : Center} {u v z : ℝ} {k m : ℕ}

def edge (c : Center) : Bool := if c.base=c.start then false else true

def R (c : Center) (k : ℕ) := k+rowShift c
def S (c : Center) (k : ℕ) := k+degreeShift c

def At (c : Center) (k m : ℕ) :=
  2*c.n = 2*S c k + R c k + offset c + m

theorem bit (c : Center) : (if edge c then 1 else 0) = offset c := by
  unfold edge offset
  split <;> rfl

theorem boundary_eq (c : Center) (hz : 0 ≤ z) :
    (c.atWeight z hz).model.boundary = if edge c then 1 else 0 := by
  by_cases h : c.base=c.start <;> simp [edge,Family.model,Center.atWeight,h]

theorem row_eq (hp : c.p=1) (hz : 0 ≤ z) (k : ℕ) :
    c.row z k =
      row (c.atWeight z hz).model 1 (S c k) c.n (R c k) (offset c) := by
  let w := c.atWeight z hz
  change w.words c.n k = row w.model 1 _ _ _ _
  rw [w.words_eq_entry _ _ c.hn,entry,← hp]
  rfl

theorem words (hp : c.p=1) (hu : 0 < u) (hv : 0 < v) (ha : At c k m)
    (hr : m < R c k) :
    c.row (u^2) k = scale (edge c) u v (R c k) m *
      profile (edge c) (v^2)⁻¹ (v/(2*u)) (R c k) (S c k) m := by
  have hz : 0 ≤ u^2 := sq_nonneg u
  have he : 2*c.n = 2*S c k + R c k + (if edge c then 1 else 0) + m := by
    rw [bit]
    exact ha
  rw [row_eq hp hz,← bit]
  exact literal (c.atWeight _ hz).model hu hv rfl (edge c) (boundary_eq c hz) hr he

theorem empty (hp : c.p=1) (hz : 0 ≤ z) (hk : 1 ≤ k)
    (hi : 2*c.n < 2*S c k + R c k + offset c) : c.row z k = 0 := by
  have hr : 1 ≤ R c k := hk.trans (Nat.le_add_right _ _)
  rw [row_eq hp hz,expand_pos _ hr,boundary_eq]
  have hb := bit c
  cases he : edge c
  · rw [he] at hb
    have h₀ : 0=offset c := hb
    rw [too_short _ (by omega : 2*c.n < 2*offset c+R c k+2*S c k)]
    simp
  rw [he] at hb
  have h₁ : 1=offset c := hb
  rw [too_short _ (by omega : 2*c.n < 2*offset c+R c k+2*S c k),
    too_short _ (by omega : 2*c.n < 2*offset c+(R c k-1)+2*S c k),mul_zero,add_zero]

end Patterns.Weighted.Excess
