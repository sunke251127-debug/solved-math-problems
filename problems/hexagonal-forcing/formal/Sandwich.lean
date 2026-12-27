import ShapeBank
import JointMinimum

/-! A geometric upper bound of the same size as a separated witness
family is automatically exact, including both uniqueness assertions.
No matching of indices is required from the external search. -/
namespace Hex.Honey.Grow
open Finset
variable {P : Finset Pt → Prop} {α β : Type} [Fintype α] [Fintype β]
variable {f : α → Finset Pt} {g : β → Finset Pt}

def Represents (P : Finset Pt → Prop) (f : α → Finset Pt) :=
  (∀ i, P (f i)) ∧ ∀ A, P A ↔ ∃! i, Congruent (f i) A

omit [Fintype α] in
theorem separated_complete (stable : ∀ {A B}, Congruent A B → P A → P B)
    (ok : ∀ i, P (f i)) (sep : ∀ i j, Congruent (f i) (f j) → i=j)
    (cover : ∀ A, P A → ∃ i, Congruent (f i) A) : Represents P f := by
  refine ⟨ok,fun A => ⟨fun a => ?_,?_⟩⟩
  · obtain ⟨i,e⟩ := cover A a
    exact ⟨i,e,fun j h => sep _ _ (h.trans e.symm)⟩
  rintro ⟨i,e,_⟩
  exact stable e (ok i)

theorem sandwich (stable : ∀ {A B}, Congruent A B → P A → P B)
    (ok : ∀ i, P (f i)) (sep : ∀ i j, Congruent (f i) (f j) → i=j)
    (cover : ∀ A, P A → ∃ j, Congruent (g j) A)
    (card : Fintype.card α=Fintype.card β) :
    Represents P f ∧ Represents P g ∧ ∃ e : α ≃ β, ∀ i, Congruent (f i) (g (e i)) := by
  choose h u using fun i => cover _ (ok i)
  have inj : Function.Injective h := by
    intro i j t
    have z := u i
    rw [t] at z
    exact sep _ _ (z.symm.trans (u j))
  have b := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩
  refine ⟨separated_complete stable ok sep ?_,separated_complete stable ?_ ?_ cover,
    Equiv.ofBijective h b,fun i => (u i).symm⟩
  · intro A a
    obtain ⟨j,t⟩ := cover A a
    obtain ⟨i,rfl⟩ := b.2 j
    exact ⟨i,(u i).symm.trans t⟩
  · intro j
    obtain ⟨i,rfl⟩ := b.2 j
    exact stable (u i).symm (ok i)
  intro j k
  obtain ⟨i,rfl⟩ := b.2 j
  obtain ⟨m,rfl⟩ := b.2 k
  exact fun t => congrArg h (sep _ _ ((u i).symm.trans (t.trans (u m))))

theorem convey_joint {A B : Finset Pt} {k : ℕ} (e : Congruent A B) (a : JointOptimal A k) :
    JointOptimal B k := ⟨e.convey a.1,e.max_count.trans a.2⟩

theorem joint_stock {T : Shelf} {k n : ℕ} (size : T.length=n)
    (r : Represents (fun A => JointOptimal A k) (fun i => (T.get i).cells.toFinset)) :
    JointCatalogue (stock T) k n := by
  have e : (stock T).length=T.length := List.length_map _
  have m (i : Fin (stock T).length) :
      ((stock T).get i).toFinset=(T.get (i.cast e)).cells.toFinset := by simp [stock]
  refine ⟨e.trans size,?_,fun A => ?_⟩
  · intro L l
    obtain ⟨i,rfl⟩ := List.get_of_mem l
    rw [m]
    exact r.1 _
  simp only [m]
  refine (r.2 A).trans ⟨?_,?_⟩
  · rintro ⟨i,h,w⟩
    refine ⟨i.cast e.symm,by simpa using h,fun j q => ?_⟩
    exact Fin.ext (congrArg (@Fin.val T.length) (w _ q))
  rintro ⟨i,h,w⟩
  refine ⟨i.cast e,h,fun j q => ?_⟩
  exact Fin.ext (congrArg (@Fin.val (stock T).length) (w (j.cast e.symm) (by simpa using q)))

end Hex.Honey.Grow
