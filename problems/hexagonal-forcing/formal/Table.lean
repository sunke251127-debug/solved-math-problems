import Basics

/-! Byte-coded natural-number tables. The small traversal below has a fixed
predicate, so the kernel need not repeatedly substitute nested Fin.succ. -/
namespace Hex.Table

def digit (n i : ℕ) : ℕ := (n >>> (8*i)) % 256
def pick (m n i : ℕ) : Fin (m+1) := ⟨digit n i % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def loop (b : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => b n && loop b n

theorem loop_ok (b : ℕ → Bool) (n : ℕ) :
    loop b n = true ↔ ∀ i, i < n → b i = true := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨e,h⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
      exact h i h'
      exact e
    · intro h
      exact ⟨h n (by omega),fun i hi => h i (by omega)⟩

def traversal {n : ℕ} (P : Fin n → Prop) [DecidablePred P] : Bool :=
  loop (fun i => if h : i < n then decide (P ⟨i,h⟩) else false) n

theorem checked {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    traversal P = true ↔ ∀ i, P i := by
  rw [traversal,loop_ok]
  constructor
  · intro h i
    simpa only [dif_pos i.isLt, decide_eq_true_eq] using h i.val i.isLt
  · intro h i hi
    rw [dif_pos hi, decide_eq_true_eq]
    exact h _

def bounded {n : ℕ} (P : Fin n → Prop) [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff _ (checked P)

end Hex.Table
