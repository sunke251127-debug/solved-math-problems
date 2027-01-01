import Mathlib.Data.Finset.Card

/-! Lifting a unique isolating set from the selected triples back to the
original family. The budget used in preservation is one BELOW the cut budget.
No restriction on the number of layers is needed for this step. -/
namespace Screening.Forest
open Finset

variable {V : Type} [DecidableEq V] {F B R : Finset (Finset V)}
  {f : Finset V} {N H : Finset V} {k : ℕ} {z : V}

def covers (F : Finset (Finset V)) (N : Finset V) :=
  ∀ e ∈ F, ∃ x ∈ e, x ∈ N

def isolates (F : Finset (Finset V)) (f U : Finset V) :=
  Disjoint f U ∧ ∀ e ∈ F, e ≠ f → ∃ x ∈ e, x ∈ U

def preserves (B F : Finset (Finset V)) (k : ℕ) :=
  ∀ U : Finset V, U.card ≤ k → covers B U → covers F U

omit [DecidableEq V] in
theorem unique_isolator (sub : R ⊆ B)
    (irred : ∃ U : Finset V, U.card ≤ k ∧ isolates B f U)
    (unique : ∀ U : Finset V, U.card ≤ k → isolates R f U → U = H) :
    isolates B f H := by
  obtain ⟨U,size,h⟩ := irred
  rw [← unique U size ⟨h.1,fun e he => h.2 e (sub he)⟩]
  exact h

theorem private_restored (sub : B ⊆ F) (keep : preserves B F k)
    (pr : ∀ e ∈ B, z ∈ e → e = f)
    (size : N.card ≤ k+1) (cut : covers F N) (restore : ¬ covers F (N.erase z)) :
    z ∈ N ∧ (N.erase z).card ≤ k ∧ isolates B f (N.erase z) := by
  have nz : z ∈ N := by
    by_contra h
    rw [erase_eq_of_notMem h] at restore
    exact restore cut
  have small : (N.erase z).card ≤ k :=
    Nat.le_of_succ_le_succ ((card_erase_add_one nz).le.trans size)
  have rest : ∀ e ∈ B, e ≠ f → ∃ x ∈ e, x ∈ N.erase z := by
    intro e he ne
    obtain ⟨x,hx,a⟩ := cut e (sub he)
    exact ⟨x,hx,mem_erase.mpr ⟨fun h => ne (pr e he (h ▸ hx)),a⟩⟩
  refine ⟨nz,small,?_,rest⟩
  apply disjoint_left.mpr
  intro a ha h
  apply restore (keep _ small ?_)
  intro e he
  by_cases eq : e = f
  · subst e
    exact ⟨a,ha,h⟩
  exact rest e he eq

theorem lift_witness (sel : R ⊆ B) (sub : B ⊆ F) (keep : preserves B F k)
    (pr : ∀ e ∈ B, z ∈ e → e = f)
    (size : N.card ≤ k+1) (cut : covers F N) (restore : ¬ covers F (N.erase z))
    (unique : ∀ U : Finset V, U.card ≤ k → isolates R f U → U = H) :
    N = insert z H ∧ covers F (insert z H) := by
  obtain ⟨nz,small,h⟩ := private_restored sub keep pr size cut restore
  have eq := unique (N.erase z) small ⟨h.1,fun e he => h.2 e (sel he)⟩
  rw [← eq,insert_erase nz]
  exact ⟨rfl,cut⟩

end Screening.Forest
