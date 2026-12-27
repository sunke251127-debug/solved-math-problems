import Patterns.SmallSignLast
import Patterns.DimerSignCross
import Patterns.JointBound

/-!
# Strict positivity of the constant coefficient

The zero-weight statement follows directly from the
unit-interval bound. Only the lower coefficients of
positive degree will need a separate sign argument.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open Axis DimerSign Finset

variable {c : Center} {z : ℝ}

def Lower (c : Center) : Prop := ∀ i : ℕ, i < R c → 0 ≤ det c i

theorem R_pos (c : Center) : 1 ≤ R c :=
  c.hk.trans (Nat.le_add_right _ _)

theorem supported (hp : 2 ≤ c.p) (hc : 0 < c.row 0 c.k) (hz : 0 ≤ z) :
    0 < c.row z c.k :=
  (c.support_fixed hz hp c.k).mpr ((c.support_fixed le_rfl hp c.k).mp hc)

theorem gap_eq (hc : 0 < c.row z c.k) :
    c.gap z = ((c.k:ℝ)+1)*wordDet c z/(c.row z c.k)^2 := by
  unfold Center.gap wordDet
  field_simp <;> ring

theorem word_zero (hc : 0 < c.row 0 c.k) : 0 < wordDet c 0 := by
  have hz : 0 < reference 1 1 0 := by
    rw [Joint.reference_zero 1 le_rfl]
    norm_num [Patterns.Weighted.scale]
  have hg := hz.trans (unit_strict le_rfl le_rfl ⟨le_rfl,zero_le_one⟩ c ⟨c.hp,c.hk⟩ hc)
  rw [gap_eq hc,lt_div_iff₀ (by positivity),zero_mul] at hg
  exact pos_of_mul_pos_right hg (by positivity)

theorem initial_pos (hc : 0 < c.row 0 c.k) : 0 < det c 0 := by
  have h := word_zero hc
  rw [wordDet,polynomial c le_rfl,evaluate,sum_eq_single_of_mem 0
    (mem_range.mpr (Nat.succ_pos _))] at h
  · simpa using h
  intro i _ hi
  rw [zero_pow hi,mul_zero]

theorem reverse_word (c : Center) (hz : 0 < z) :
    wordDet c z = z^(R c)*reverseAt (R c) (det c) z⁻¹ := by
  rw [wordDet,polynomial c hz.le,reverse_eval _ _ hz]

theorem entry_nn (c : Center) (k i : ℕ) : 0 ≤ entryAt c k i := by
  rw [entry_nat]
  exact Space.term_nn _ _ _ _ _ _ _

end Patterns.Weighted.SmallSign
