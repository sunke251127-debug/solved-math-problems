import Patterns.RatioLiteral
import Patterns.LongPatternBinomial

/-!
# Where is the nominal leading coefficient present?

An even row has a single all-dimer shift. An odd row can
start at the same shift only if its boundary term is present.
The statement includes zero entries from the guards.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Axis Joint Finset

variable {n s a p b : ℕ}

theorem shift_pos (ha : a+s ≤ n) : 0 < shifted n s a := by
  rw [shifted,if_pos (by omega)]
  exact_mod_cast Nat.choose_pos (by omega : s ≤ n-a)

theorem shift_zero (ha : n < a+s) : shifted n s a = 0 := by
  unfold shifted
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-a < s),Nat.cast_zero]
  rfl

theorem first_pos (hp : 1 ≤ p) (hn : a+s+1 ≤ n) :
    0 < ∑ i ∈ range p, shifted n s (a+i+1) := by
  apply sum_pos'
  · exact fun i _ => LongPattern.shift_nonnegative _ _ _
  exact ⟨0,mem_range.mpr hp,shift_pos (by omega)⟩

theorem first_zero (hn : n < a+s+1) (p : ℕ) :
    (∑ i ∈ range p, shifted n s (a+i+1)) = 0 :=
  sum_eq_zero fun i _ => shift_zero (by omega)

theorem top_iff (hp : 1 ≤ p) (r : ℕ) :
    0 < rev p b s n 0 r a ↔
      a+r/2*p+s+(if r%2 = 0 ∨ 0 < b then 0 else 1) ≤ n := by
  by_cases he : r%2 = 0
  · rw [if_pos (.inl he),Nat.add_zero]
    have hv := even_top p b s n (r/2) a
    rw [show 2*(r/2) = r by omega] at hv
    rw [hv]
    exact ⟨fun h => le_of_not_gt fun hh => h.ne (shift_zero hh).symm,shift_pos⟩
  have hv := odd_top p b s n (r/2) a
  rw [show 2*(r/2)+1 = r by omega] at hv
  rw [hv]
  by_cases hb : 0 < b
  · rw [if_pos (.inr hb),Nat.add_zero]
    constructor
    · intro h
      by_contra! hh
      rw [first_zero (by omega : n < a+r/2*p+s+1),shift_zero hh,mul_zero,mul_zero,
        add_zero] at h
      exact lt_irrefl _ h
    intro h
    apply add_pos_of_nonneg_of_pos
    · exact mul_nonneg (by positivity)
        (sum_nonneg fun i _ => LongPattern.shift_nonnegative _ _ _)
    exact mul_pos (by positivity) (shift_pos h)
  rw [if_neg (not_or.mpr ⟨he,hb⟩),show b = 0 by omega,Nat.cast_zero,zero_mul,add_zero]
  constructor
  · intro h
    by_contra! hh
    rw [first_zero hh,mul_zero] at h
    exact lt_irrefl _ h
  exact fun h => mul_pos (by positivity) (first_pos hp h)

def needed (c : Center) :=
  offset c + (c.k+rowShift c)/2*c.p + (c.k+degreeShift c) +
    (if (c.k+rowShift c)%2 = 0 ∨ 0 < boundary c then 0 else 1)

theorem needed_iff (c : Center) :
    needed c ≤ c.n ↔ 0 < entryAt c 0 c.k := (top_iff c.hp _).symm

end Patterns.Weighted.Ratio
