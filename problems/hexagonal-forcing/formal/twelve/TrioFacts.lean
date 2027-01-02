import TrioBins

/-! Four complete rows solve the equality case of a sharp inequality for intrinsic side counts. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

open Books.Trio

def threeRows : Finset (Fin 24) := {8,10,14,16}

theorem many_iff : Many A ↔ Part threeRows A := by
  rw [maximal_iff]
  simp only [Part,threeRows,mem_insert,mem_singleton]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨8,.inl rfl,h⟩
    · exact ⟨10,.inr (.inl rfl),h⟩
    · exact ⟨14,.inr (.inr (.inl rfl)),h⟩
    exact ⟨16,.inr (.inr (.inr rfl)),h⟩
  rintro ⟨i,ei,h⟩
  rcases ei with rfl|rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr h))

theorem many_stable : Stable Many :=
  fun z v => many_iff.mpr (stable z (many_iff.mp v))

theorem many_plain (h : Many A) : Asymmetric A :=
  plain_remainder.2 _ (other (many_iff.mp h))

theorem max_sides :
    (∀ A, Optimal A 10 → (read A 24).card+(read A 20).card≤3) ∧ ∃ A, Many A := by
  obtain ⟨A,_,h⟩ := absent_witness 8
  exact ⟨fun _ a => (tri_read a).1,A,maximal_iff.mpr (.inl h)⟩

theorem sum_three
    (x : CountsClasses (OfTree 15) 7562) (y : CountsClasses (OfTree 17) 6802)
    (z : CountsClasses (OfTree 23) 17431) :
    CountsClasses (Part threeRows) 32327 := by
  have f := single (i:=16) z
  have g := plus (i:=14) twenty_one f (by decide)
  have h := plus (i:=10) y g (by decide)
  exact plus (i:=8) x h (by decide)

theorem by_sides (x : CountsClasses (Part threeRows) 32327) :
    CountsClasses Many 32327 ∧ DirectCount Many 64654 := by
  have z : CountsClasses Many 32327 := x.rewrite fun _ => many_iff.symm
  exact ⟨z,z.doubled many_stable (fun _ h => (many_plain h).no_flip)⟩

theorem advance (a : CountsClasses EightTrees 252025)
    (x : CountsClasses (Part threeRows) 32327) :
    284372≤Grow.N 10 ∧ CountsClasses (Tail threeRows) (Grow.N 10-284352) := by
  obtain ⟨u,v⟩ := split a x
  rw [show threeRows.card=4 by decide] at u
  exact ⟨by omega,v⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
