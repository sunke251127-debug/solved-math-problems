import Patterns.CappedRuns
import Patterns.NestedRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Nonnegative recurrences for consecutive nested thresholds, with
arbitrary common weight z. These also give small literal witnesses. -/

noncomputable section
namespace Patterns.Nested
open Chain Weighted

variable (u : Bool) (l : ℕ) (z : ℝ)

private theorem sum_nonneg (n : ℕ) (f : List Bool → ℝ) (h : ∀ w, 0 ≤ f w) :
    0 ≤ sumWords n f := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih => exact ih _ fun _ => add_nonneg (h _) (h _)

theorem Chain.side_nonneg (p : Chain) (u v : Bool) (l n k : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ p.side u v l n (mark z k) := by
  unfold side pref
  apply sum_nonneg
  intro w
  split
  · unfold Chain.marked mark
    split <;> positivity
  · exact le_rfl

theorem Chain.A_init (p : Chain) (u : Bool) (l k : ℕ) (z : ℝ) :
    p.A u l z 0 k = if u = true ∧ k = 0 then 1 else 0 := by
  cases u <;> simp [A, side_zero, mark, eq_comm]

theorem Chain.B_init (p : Chain) (u : Bool) (l k : ℕ) (z : ℝ) :
    p.B u l z 0 k = if u = false ∧ k = 0 then 1 else 0 := by
  cases u <;> simp [B, side_zero, mark, eq_comm]

def tailB (n k i : ℕ) : ℝ :=
  if i ≤ n ∧ i ≤ k then z^i * staircase.B u l z (n-i) (k-i) else 0

def jump (n k i : ℕ) : ℝ :=
  if i = n ∧ i = k ∧ u = false then z^i
  else if i < n ∧ i < k then z^i * staircase.A u l z (n-(i+1)) (k-(i+1))
  else 0

private theorem jump_eq (n k i : ℕ) :
    jump u l z n k i = tailB u l z n k i - staircase.band u l z n k i i := by
  simp only [jump, tailB, band, show staircase.width i = i+1 by rfl]
  by_cases hi : i ≤ n ∧ i ≤ k
  · rw [if_pos hi]
    rcases Nat.eq_or_lt_of_le hi.1 with hn | hn
    · subst n
      simp [B_init, show k-i=0 ↔ i=k by omega, and_comm]
    · rcases Nat.eq_or_lt_of_le hi.2 with hk | hk
      · subst k
        simp [show i ≠ n by omega, show i+1 ≤ n from hn, B_zero]
      · rw [if_neg (by omega), if_pos ⟨hn,hk⟩, if_pos (by omega),
          show n-i=n-(i+1)+1 by omega, show k-i=k-(i+1)+1 by omega, B_succ]
        ring
  · rw [if_neg hi, if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]

private theorem partial_step (n k m : ℕ) :
    staircase.B u l z n k + ∑ i ∈ Finset.range m,
      (staircase.band u l z n k i (i+1) - staircase.band u l z n k i i) =
    (∑ i ∈ Finset.range m, jump u l z n k i) + tailB u l z n k m := by
  induction m with
  | zero => simp [tailB]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih, jump_eq]
    have e : staircase.band u l z n k m (m+1) = tailB u l z n k (m+1) := rfl
    rw [e]
    ring

/-- Each summand is nonnegative at any nonnegative weight. -/
theorem staircase_step (n k : ℕ) :
    staircase.A u l z (n+1) k = staircase.A u l z n k +
      (∑ i ∈ Finset.range l, jump u l z n k i) + tailB u l z n k l := by
  have h := staircase.A_succ u l n k z
  rw [partial_step] at h
  linarith

theorem jump_nonneg (hz : 0 ≤ z) (n k i : ℕ) : 0 ≤ jump u l z n k i := by
  unfold jump
  split
  · exact pow_nonneg hz _
  · split
    · exact mul_nonneg (pow_nonneg hz _) (staircase.side_nonneg _ _ _ _ _ _ hz)
    · exact le_rfl

theorem tailB_nonneg (hz : 0 ≤ z) (n k i : ℕ) : 0 ≤ tailB u l z n k i := by
  unfold tailB
  split
  · exact mul_nonneg (pow_nonneg hz _) (staircase.side_nonneg _ _ _ _ _ _ hz)
  · exact le_rfl

end Patterns.Nested
