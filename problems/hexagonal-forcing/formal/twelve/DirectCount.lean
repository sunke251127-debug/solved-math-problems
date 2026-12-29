import DirectMotion
import Sandwich

/-! Counting classes for translations and rotations, without
identifying the two handed forms of a chiral system. -/
namespace Hex.Honey.Grow
open Finset
set_option autoImplicit false
variable {P : Finset Pt → Prop} {n m : ℕ} {A : Finset Pt}

def DirectCount (P : Finset Pt → Prop) (n : ℕ) :=
  ∃ f : Fin n → Finset Pt, (∀ i, P (f i)) ∧ ∀ A, P A ↔ ∃! i, Direct (f i) A

theorem DirectCount.unique (h : DirectCount P n) (u : DirectCount P m) : n=m := by
  have step {n m} (x : DirectCount P n) (y : DirectCount P m) : n≤m := by
    obtain ⟨f,r,b⟩ := x
    obtain ⟨g,_,v⟩ := y
    choose p q using fun i => ((v _).mp (r i)).exists
    have j : Function.Injective p := by
      intro i j e
      have d := q i
      rw [e] at d
      exact ((b _).mp (r j)).unique (d.symm.trans (q j)) (ParityMotion.refl _)
    simpa using Fintype.card_le_of_injective p j
  exact le_antisymm (step h u) (step u h)

theorem DirectCount.from_type {α : Type} [Fintype α] (f : α → Finset Pt)
    (s : ∀ {A B}, Congruent A B → P A → P B)
    (v : ∀ i, P (f i)) (e : ∀ i j, Direct (f i) (f j) → i=j)
    (c : ∀ A, P A → ∃ i, Direct (f i) A)
    (w : Fintype.card α=n) : DirectCount P n := by
  let d := Fintype.equivFinOfCardEq w
  refine ⟨f ∘ d.symm,fun i => v _,fun A => ⟨fun a => ?_,?_⟩⟩
  · obtain ⟨i,m⟩ := c A a
    refine ⟨d i,by simpa using m,fun j t => ?_⟩
    apply d.symm.injective
    rw [Equiv.symm_apply_apply]
    exact e _ _ (t.trans m.symm)
  rintro ⟨j,t,_⟩
  exact s t.congruent (v _)

def reversed (A : Finset Pt) := A.image (Pose.map ⟨0,0,true⟩)

theorem reversed_by (A : Finset Pt) : ParityMotion true A (reversed A) :=
  ⟨⟨0,0,true⟩,rfl,rfl⟩

end Hex.Honey.Grow
