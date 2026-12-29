import Patterns.AxisFlowWordRow

/-!
# Strict comparisons for actual word counts

After clearing the positive central count the allowance
is a scalar inequality. All order and slot shifts in the two
neighbors are accounted for before invoking that inequality.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

theorem target_strict {b v : ℝ} (k s : ℕ) (hb : 0 < b)
    (h : ((s:ℝ)+1)*v < (s:ℝ)*(1+e)*b^2) :
    target k s e < ((k:ℝ)+1)*(1-v/b^2) := by
  rw [target,div_mul_eq_mul_div,mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [lt_sub_comm,div_lt_iff₀ (by positivity),sub_mul,one_mul,
    lt_sub_comm,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [h]

def DeepWord (c : Center) : Prop := (3*slotsAt c+4)*max c.p 4 ≤ usable c

theorem DeepWord.long (h : DeepWord c) : LongWord c :=
  le_trans (Nat.mul_le_mul_left _ (le_max_left c.p 4)) h

theorem LongWord.deep (h : LongWord c) (hp : 4 ≤ c.p) : DeepWord c := by
  rw [DeepWord,max_eq_left hp]
  exact h

theorem deep_word_diagonal (c : Center) (hz : 0 ≤ z) (hl : DeepWord c)
    (he : Common (c.atWeight z hz).model c.p (usable c) (slotsAt c) (orderAt c) e) :
    target c.k (orderAt c) e < c.gap z := by
  have hk := c.hk
  obtain ⟨hr,hs,hu⟩ := slot_range c
  have ht := deep_restore (c.atWeight z hz).model c.hp (hk.trans hr) (hk.trans hs)
    (by omega) hl he
  rw [Center.gap]
  apply target_strict c.k (orderAt c) (long_positive c hz hl.long)
  rw [word_row c hz (c.k-1),word_row c hz (c.k+1),word_row c hz c.k]
  rw [show c.k-1+degreeShift c=orderAt c-1 by unfold orderAt; omega,
    show c.k-1+rowShift c=slotsAt c-1 by unfold slotsAt; omega,
    show c.k+1+degreeShift c=orderAt c+1 by unfold orderAt; omega,
    show c.k+1+rowShift c=slotsAt c+1 by unfold slotsAt; omega]
  exact ht

theorem word_diagonal (c : Center) (hz : 0 ≤ z) (hp : 4 ≤ c.p) (hl : LongWord c)
    (he : Common (c.atWeight z hz).model c.p (usable c) (slotsAt c) (orderAt c) e) :
    target c.k (orderAt c) e < c.gap z :=
  deep_word_diagonal c hz (hl.deep hp) he

end Patterns.Weighted.AxisFlow
