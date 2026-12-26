import Patterns.LastShiftNumber

/-!
# Where the integer search may start

The path taking only unit shifts gives support. The cutoff for
the right neighbor gives a second, independent condition ensuring
that all three realized rows agree with their continuations.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Finset Axis Joint LastShift

private theorem shift (n s a : ℕ) :
    0 ≤ shifted n s a ∧ (a+s ≤ n → 0 < shifted n s a) := by
  by_cases h : a ≤ n
  · rw [shifted,if_pos h]
    exact ⟨by positivity,fun _ => Nat.cast_pos.mpr (Nat.choose_pos (by omega))⟩
  simp [shifted,h,show ¬a+s ≤ n by omega]

theorem support {Z : ℝ} (m : Model Z) {p : ℕ} (hp : 1 ≤ p) (s n r a : ℕ) :
    0 ≤ row m p s n r a ∧ (a+r+s ≤ n → 0 < row m p s n r a) := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => simpa [row] using shift n s a
    | 1 =>
      rw [row]
      have hf (i : ℕ) (_ : i ∈ range p) := (shift n s (a+i+1)).1
      have hb := mul_nonneg m.hb (shift n s a).1
      refine ⟨add_nonneg (sum_nonneg hf) hb,fun hn => add_pos_of_pos_of_nonneg ?_ hb⟩
      exact sum_pos' hf ⟨0,mem_range.mpr hp,(shift n s _).2 (by omega)⟩
    | j+2 =>
      rw [row]
      have hf (i : ℕ) (_ : i ∈ range p) := (ih (j+1) (by omega) (a+i+1)).1
      have hb := mul_nonneg m.hz (ih j (by omega) (a+p)).1
      refine ⟨add_nonneg (sum_nonneg hf) hb,fun hn => add_pos_of_pos_of_nonneg ?_ hb⟩
      exact sum_pos' hf ⟨0,mem_range.mpr hp,(ih (j+1) (by omega) _).2 (by omega)⟩

def entry (c : Center) := offset c + (c.k+rowShift c) + (c.k+degreeShift c)
def start (c : Center) := max (LastShift.cutoff c) (entry c)

variable {c : Center} {z : ℝ} {n : ℕ}

theorem start_pos (c : Center) : 1 ≤ start c :=
  le_trans (show 1 ≤ entry c by unfold entry; have := c.hk; omega) (le_max_right _ _)

theorem active (hz : 0 ≤ z) (hn : start c ≤ n) : 0 < counts c z n c.k := by
  let w := c.atWeight z hz
  change 0 < w.words n c.k
  rw [w.words_eq_entry _ _ ((start_pos _).trans hn),Patterns.Weighted.entry]
  exact (support w.model (p:=c.p) c.hp _ n _ _).2 ((le_max_right _ _).trans hn)

theorem start_bound (c : Center) :
    start c ≤ max (1+(c.k+2)*c.p) (2*c.k+2) := by
  have hs : offset c + rowShift c + degreeShift c ≤ 2 := by
    cases h : c.base <;> cases h' : c.start <;>
      simp [offset,rowShift,degreeShift,h,h']
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hu : offset c ≤ 1 := by unfold offset; split <;> omega
  have he := Nat.mul_le_mul_right c.p (show c.k+1+rowShift c ≤ c.k+2 by omega)
  unfold start LastShift.cutoff entry
  omega

end Patterns.Weighted.IntegerSearch
