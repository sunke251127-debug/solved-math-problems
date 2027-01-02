import Patterns.AxisFlowTightVariance

/-!
# Length displacement at the actual order

Sum the bound on the translated Pascal defect over
the required integer shifts. The offset may be anywhere
in a full step, including the double-step endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem LongRange.shift_one (h : LongRange p n r s) (m : Model Z)
    (hi : i ≤ r) (ha : a+1 ≤ p) :
    1-loadFactor p n s^2/2 ≤
      freeMean (tier m p n i a) s - freeMean (tier m p n i (a+1)) s := by
  have hs := h.order
  obtain ⟨s,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have hh : i ≤ r+1 := by omega
  have hf := h.room_pos m hh (by omega : a ≤ p) (by omega : s+1 ≤ s+1+1)
  have hg := h.room_pos m hh ha (by omega : s ≤ s+1+1)
  have hg' := h.room_pos m hh ha (by omega : s+1 ≤ s+1+1)
  have hn := (h.room hh ha).le
  apply load_defect h.toReserve.positive (h.mean_floor m hi ha (Nat.le_succ s))
    (h.variance m hh ha (Nat.le_succ s))
  rw [Nat.cast_succ]
  exact pascal_defect hf hg hg' (tier_pascal m p n i a s hn) (tier_pascal m p n i a (s+1) hn)

theorem LongRange.shift (h : LongRange p n r s) (m : Model Z)
    (hi : i ≤ r) (hd : d ≤ p) :
    (1-loadFactor p n s^2/2)*d ≤
      freeMean (tier m p n i 0) s - freeMean (tier m p n i d) s ∧
    freeMean (tier m p n i 0) s - freeMean (tier m p n i d) s ≤ d := by
  constructor
  · induction d with
    | zero => simp
    | succ d ih =>
      have ht := h.shift_one m hi hd
      rw [Nat.cast_succ]
      linarith only [ht,ih (by omega)]
  have hi' : i ≤ r+1 := by omega
  have hh := (offset_bounds m h.hp h.hr hi' (h.room hi' (by omega : 0+d ≤ p)) h.order_le).2
  rw [zero_add] at hh
  exact hh

end Patterns.Weighted.AxisFlow
