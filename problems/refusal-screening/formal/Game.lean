import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A strategy tree for irreversible offers and non-committing paid probes.
S is a predicate on the hidden, fixed refusal set F.
The entire accepted prefix is retained. We even allow offers outside the network.
Such offers cannot be accepted by a winning strategy if the goal requires a legal path.
-/
namespace Screening
variable {V : Type} [DecidableEq V]

abbrev World (V : Type) := Finset V → Prop
abbrev Goal (V : Type) := Finset V → List V → Prop

def Clear (F : Finset V) (xs : List V) := ∀ i ∈ xs, i ∉ F
def Yes (S : World V) (i : V) : World V := fun F => S F ∧ i ∉ F
def No (S : World V) (i : V) : World V := fun F => S F ∧ i ∈ F
def Sub (S S' : World V) := ∀ F, S F → S' F
def Budget (V : Type) (r : ℕ) : World V := fun F => F.card ≤ r

inductive Win (G : Goal V) : World V → List V → ℕ → Prop where
  | finish {S : World V} {p b} : (∀ F, S F → G F p) → Win G S p b
  | pay {S p b} (i : V) :
      Win G (Yes S i) p b → Win G (No S i) p b → Win G S p (b+1)
  | offer {S p b} (i : V) :
      Win G (Yes S i) (p ++ [i]) b → Win G (No S i) p b → Win G S p b

variable {G : Goal V} {S : World V} {p : List V} {b : ℕ}

omit [DecidableEq V] in
theorem Win.mono (w : Win G S p b) {c : ℕ} (hc : b ≤ c) : Win G S p c := by
  induction w generalizing c with
  | finish h => exact .finish h
  | pay i _ _ iy ineg =>
      cases c with
      | zero => omega
      | succ t => exact .pay i (iy (by omega)) (ineg (by omega))
  | offer i _ _ iy ineg => exact .offer i (iy hc) (ineg hc)

theorem Win.continuation (w : Win G S p b) (F : Finset V) (h : S F) :
    ∃ u, G F (p ++ u) := by
  induction w with
  | finish e => exact ⟨[], by simpa using e F h⟩
  | pay i _ _ iy ineg =>
      by_cases hi : i ∈ F
      · exact ineg ⟨h,hi⟩
      · exact iy ⟨h,hi⟩
  | offer i _ _ iy ineg =>
      by_cases hi : i ∈ F
      · exact ineg ⟨h,hi⟩
      · obtain ⟨u,hg⟩ := iy ⟨h,hi⟩
        exact ⟨i::u, by simpa using hg⟩

omit [DecidableEq V] in
theorem known (q : List V) (h : ∀ F, S F → Clear F q)
    (next : ∀ R, Sub R S → Win G R (p ++ q) b) : Win G S p b := by
  induction q generalizing p S with
  | nil => simpa using next S (fun _ hx => hx)
  | cons i q ih =>
      apply Win.offer i
      · apply ih (p := p ++ [i])
        · exact fun F hf j hj => h F hf.1 j (List.mem_cons_of_mem _ hj)
        · intro R hR
          simpa using next R (fun F hf => (hR F hf).1)
      · exact .finish (fun F hf => (h F hf.1 i (by simp) hf.2).elim)

omit [DecidableEq V] in
theorem screen (q : List V)
    (yes : ∀ R, Sub R S → (∀ F, R F → Clear F q) → Win G R p b)
    (no : ∀ i ∈ q, ∀ R, Sub R S → (∀ F, R F → i ∈ F) → Win G R p b) :
    Win G S p (b + q.length) := by
  induction q generalizing S with
  | nil =>
      simpa using yes S (fun _ hx => hx) (by simp [Clear])
  | cons i q ih =>
      rw [List.length_cons, ← Nat.add_assoc]
      apply Win.pay i
      · apply ih
        · intro R hR hp
          refine yes R (fun F hf => (hR F hf).1) ?_
          intro F hf j hj
          rcases List.mem_cons.mp hj with e|m
          · subst j
            exact (hR F hf).2
          · exact hp F hf j m
        · exact fun j hj R hR => no j (by simp [hj]) R (fun F hf => (hR F hf).1)
      · apply Win.mono (b := b) _ (by omega)
        exact no i (by simp) _ (fun _ hf => hf.1) (fun _ hf => hf.2)

end Screening
