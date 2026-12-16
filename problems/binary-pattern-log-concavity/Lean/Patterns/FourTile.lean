import Patterns.FourStep

/-! Delay coefficients have a positive left endpoint, and vanish
past twice the number of steps. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

def tile : ℕ → Length.Coeffs
  | 0 => fun i => if i=0 then 1 else 0
  | 1 => fun i => if i=0 then (w.e.toNat:ℝ) else if i≤2 then 1 else 0
  | j+2 => advance w.z (tile j) (tile (j+1))

theorem active (j : ℕ) : Active (w.tile j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact ⟨fun i => by simp [tile]; split <;> norm_num,0,by simp [tile]⟩
    | 1 =>
      refine ⟨fun i => ?_,1,by simp [tile]⟩
      simp only [tile]
      split_ifs <;> positivity
    | j+2 =>
      have ha := ih j (by omega)
      have hb := ih (j+1) (by omega)
      exact (hb.plus (ha.blended hb w.hz).shifted).shifted

theorem tile_nn (j i : ℕ) : 0 ≤ w.tile j i := (w.active j).nn i

theorem off {j i : ℕ} (h : i < j-w.e.toNat ∨ 2*j < i) : w.tile j i=0 := by
  have hb : w.e.toNat ≤ 1 := by cases w.e <;> decide
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    match j with
    | 0 => simp [tile,show i ≠ 0 by omega]
    | 1 =>
      by_cases hi : i=0
      · subst i
        cases e : w.e <;> simp [e] at h
        simp [tile,e]
      simp [tile,hi,show ¬ i ≤ 2 by omega]
    | j+2 =>
      rw [tile,advance_full]
      match i with
      | 0 => simp [blend,shift]
      | 1 =>
        have ht : w.tile (j+1) 0=0 := ih _ (by omega) (by omega)
        simp [blend,shift,ht]
      | a+2 =>
        simp only [blend,shift,Pi.add_apply]
        rw [ih j (by omega) (show a < j-w.e.toNat ∨ 2*j < a by omega),
            ih (j+1) (by omega) (show a+1 < j+1-w.e.toNat ∨ 2*(j+1) < a+1 by omega),
            ih (j+1) (by omega) (show a < j+1-w.e.toNat ∨ 2*(j+1) < a by omega)]
        ring

theorem tile_pos {j i : ℕ} (ha : j-w.e.toNat ≤ i) (hb : i ≤ 2*j) :
    0 < w.tile j i := by
  have he : w.e.toNat ≤ 1 := by cases w.e <;> decide
  induction j generalizing i with
  | zero =>
    obtain rfl : i=0 := by omega
    simp [tile]
  | succ j ih =>
    cases j with
    | zero =>
      rw [tile]
      cases h : w.e <;> simp [h] at ha <;> interval_cases i <;> norm_num
    | succ j =>
      rw [tile,advance_full]
      match i with
      | 0 => omega
      | 1 =>
        simp only [blend,shift,Pi.add_apply,mul_zero,zero_add,add_zero]
        exact ih (by omega) (by omega)
      | a+2 =>
        simp only [blend,shift,Pi.add_apply]
        apply add_pos_of_nonneg_of_pos (mul_nonneg w.hz (w.tile_nn _ _))
        rcases le_or_gt (a+1) (2*(j+1)) with h|h
        · exact add_pos_of_pos_of_nonneg (ih (by omega) h) (w.tile_nn _ _)
        · exact add_pos_of_nonneg_of_pos (w.tile_nn _ _) (ih (by omega) (by omega))

end Law

end Patterns.Four
