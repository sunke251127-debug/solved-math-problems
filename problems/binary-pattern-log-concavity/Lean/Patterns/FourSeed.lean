import Patterns.FourLocal

/-! The first three rows give the initial comparisons for both possible
left boundaries. The parameter z runs over the full real interval. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial Length

namespace Law
variable (w : Law)

private theorem seed_order (j : ℕ) (hj : j ≤ 2) :
    Precedes (w.tile j) (w.tile (j+1)) := by
  apply w.compare_tile _ (w.active _)
  · intro i hi; exact w.off (by omega)
  intro i hi hu
  have ha := w.hz
  have hb := w.hz'
  cases he : w.e <;> simp [he] at hi <;>
    interval_cases j <;> interval_cases i <;>
    norm_num [tile,advance,aux,blend,shift,he] <;> nlinarith

private theorem seed_middle : Precedes (w.tile 3) (aux w.z (w.tile 2) (w.tile 3)) := by
  apply w.compare_tile _ ((w.active 2).blended (w.active 3) w.hz).shifted
  · rintro (_|i) hi
    · rfl
    change w.z*w.tile 2 i+w.tile 3 i=0
    rw [w.off (j := 2) (i := i) (by omega),w.off (j := 3) (i := i) (by omega)]
    ring
  intro i hi hu
  have ha := w.hz
  have hb := w.hz'
  have hc : w.z^2 ≤ w.z := by nlinarith
  have hd : w.z^3 ≤ w.z^2 := by nlinarith [mul_le_mul_of_nonneg_left hc ha]
  cases he : w.e <;> simp [he] at hi <;> interval_cases i <;>
    norm_num [tile,advance,aux,blend,shift,he] <;> nlinarith

private theorem seed_after : Precedes (shift (w.tile 2)) (blend w.z (w.tile 3) (shift (w.tile 3))) := by
  apply w.compare_shift _ ((w.active 3).blended (w.active 3).shifted w.hz)
  · rintro (_|i) hi
    · rw [blend,shift,w.off (j := 3) (i := 0) (by cases w.e <;> decide)]; ring
    rw [blend,shift,w.off (j := 3) (i := i+1) (by omega),w.off (j := 3) (i := i) (by omega)]
    ring
  intro i hi hu
  have ha := w.hz
  have hb := w.hz'
  have hc : w.z^2 ≤ w.z := by nlinarith
  have hd : w.z^3 ≤ w.z^2 := by nlinarith [mul_le_mul_of_nonneg_left hc ha]
  cases he : w.e <;> simp [he] at hi <;> interval_cases i <;>
    norm_num [tile,advance,aux,blend,shift,he] <;> nlinarith

theorem coupled (j : ℕ) (hj : 2 ≤ j) : Coupled w.z (w.tile j) (w.tile (j+1)) := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨w.seed_order _ le_rfl,w.seed_middle,w.seed_after⟩
  | succ j _ ih =>
    rw [tile]
    exact ih.next (w.active _) (w.active _) w.hz w.hz'

theorem tile_minor (j : ℕ) : Precedes (w.tile j) (w.tile (j+1)) := by
  rcases le_total j 2 with h|h
  · exact w.seed_order _ h
  exact (w.coupled j h).before

end Law

end Patterns.Four
