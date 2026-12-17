import Patterns.EventualExamples

/-! A finite reversal at a positive integer weight strictly below the
critical weight. The same test passes for all sufficiently long words. -/

noncomputable section
open Filter
namespace Patterns.Weighted.Eventual
open Family

private def choose (n s a : ℕ) :=
  if a ≤ n then (n-a).descFactorial s / s.factorial else 0

private def eval (n s : ℕ) : ℕ → ℕ → ℕ
  | 0, a => choose n s a
  | 1, a => choose n s (a+1)
  | i+2, a => eval n s (i+1) (a+1) + 17*eval n s i (a+1)

def witness : Family 17 := shortest 1 le_rfl 17 (by norm_num)

private theorem choose_eq (n s a : ℕ) : shifted n s a = (choose n s a:ℝ) := by
  unfold shifted choose
  rw [Nat.choose_eq_descFactorial_div_factorial]
  split <;> simp

private theorem eval_eq (n s i a : ℕ) :
    row witness.model 1 s n i a = (eval n s i a:ℝ) := by
  have hz : witness.model.z=17 := rfl
  have he : witness.model.boundary=0 := rfl
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    match i with
    | 0 | 1 => simp [row,eval,choose_eq,he]
    | i+2 =>
      rw [row,eval,Finset.sum_range_one,add_zero,hz,ih i (by omega),ih (i+1) (by omega)]
      push_cast
      rfl

private theorem literal (n k : ℕ) (hn : 1 ≤ n) :
    witness.words n k = (eval n (k+1) k 0:ℝ) := by
  rw [words_eq_entry _ _ _ hn]
  exact eval_eq _ _ _ _

theorem short_counts :
    witness.words 35 16 = 110719561043033334 ∧
    witness.words 35 17 = 123291672486411123 ∧
    witness.words 35 18 = 139556271423828090 := by
  rw [literal _ _ (by decide),literal _ _ (by decide),literal _ _ (by decide)]
  exact_mod_cast (show eval 35 17 16 0 = 110719561043033334 ∧
    eval 35 18 17 0 = 123291672486411123 ∧
    eval 35 19 18 0 = 139556271423828090 by decide +kernel)

theorem reversal :
    (0 < witness.words 35 17 ∧ witness.gap false 35 17 < 0) ∧
    (∀ (w : Family 17) (k : ℕ), 17 ≤ k →
      ∀ᶠ n : ℕ in atTop, 0 < w.words n k ∧ 0 < w.gap false n k) := by
  constructor
  · obtain ⟨a,b,c⟩ := short_counts
    norm_num [Family.gap,a,b,c]
  intro w k hk
  obtain ⟨t,ht⟩ := (critical_exists (by decide : 17%2=1)).exists
  have he := bracket (a:=17) (b:=18) (d:=1) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ht.pos ht.eq
  have h : passes 1 17 17 := by
    rw [first_open_one.passes_iff le_rfl ht (by norm_num)]
    norm_num at he ⊢
    first | exact he.1 | exact he.1.lt_or_eq
  exact all_columns le_rfl (by norm_num) (K:=17) (by decide) le_rfl (by decide)
    (by decide) h w w.hp hk

end Patterns.Weighted.Eventual
