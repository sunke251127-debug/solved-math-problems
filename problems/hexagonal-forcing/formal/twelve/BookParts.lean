import Roster12
import DirectDouble

/-! Disjoint sums of invariant families, for either convention on reflected copies. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}
variable {P Q : Finset Pt → Prop}

theorem _root_.Hex.Honey.Grow.CountsClasses.rewrite (a : CountsClasses P n)
    (e : ∀ A, P A ↔ Q A) : CountsClasses Q n :=
  (show P=Q from funext fun A => propext (e A)) ▸ a

theorem no_entries (a : CountsClasses P 0) (x : P A) : False := by
  obtain ⟨_,_,r⟩ := a
  obtain ⟨i,_⟩ := ((r _).mp x).exists
  exact Fin.elim0 i

theorem unite (a : CountsClasses P n) (b : CountsClasses Q k)
    (h : ∀ A, P A → Q A → False) : CountsClasses (fun A => P A ∨ Q A) (n+k) := by
  obtain ⟨f,m,u⟩ := a
  obtain ⟨g,d,v⟩ := b
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Fin n ⊕ Fin k)=n+k by simp)
  refine ⟨Sum.elim f g ∘ e.symm,?_,?_⟩
  · intro i
    simp only [Function.comp_apply]
    cases e.symm i with
    | inl i => exact .inl (m _)
    | inr j => exact .inr (d _)
  intro A
  constructor
  · rintro (x|x)
    · obtain ⟨i,w,y⟩ := (u A).mp x
      refine ⟨e (.inl i),by simpa using w,?_⟩
      intro j t
      apply e.symm.injective
      rw [Equiv.symm_apply_apply]
      simp only [Function.comp_apply] at t
      cases z : e.symm j with
      | inl l => rw [z] at t; exact congrArg Sum.inl (y _ t)
      | inr l =>
        rw [z] at t
        have r : Q A := (v A).mpr ⟨l,t,fun s q => ((v _).mp (d l)).unique
          (q.trans t.symm) (Congruent.refl _)⟩
        exact (h A x r).elim
    obtain ⟨i,w,y⟩ := (v A).mp x
    refine ⟨e (.inr i),by simpa using w,?_⟩
    intro j t
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    simp only [Function.comp_apply] at t
    cases z : e.symm j with
    | inr l => rw [z] at t; exact congrArg Sum.inr (y _ t)
    | inl l =>
      rw [z] at t
      have r : P A := (u A).mpr ⟨l,t,fun s q => ((u _).mp (m l)).unique
        (q.trans t.symm) (Congruent.refl _)⟩
      exact (h A r x).elim
  rintro ⟨j,t,_⟩
  simp only [Function.comp_apply] at t
  cases z : e.symm j with
  | inl i =>
    rw [z] at t
    exact .inl ((u A).mpr ⟨i,t,fun s q => ((u _).mp (m i)).unique
      (q.trans t.symm) (Congruent.refl _)⟩)
  | inr i =>
    rw [z] at t
    exact .inr ((v A).mpr ⟨i,t,fun s q => ((v _).mp (d i)).unique
      (q.trans t.symm) (Congruent.refl _)⟩)

end Saddle
end Grow
end Hex.Honey
