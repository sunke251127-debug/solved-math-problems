import JointTables

/-! The first collision for the distribution with multiplicities.
The two leading frequencies suffice to detect equality of the whole distribution
on the first four catalogues. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
variable {A B : Finset Pt} {k n : ℕ} {T : Stock}

noncomputable def leadPair (k : ℕ) (A : Finset Pt) :=
  (frequency A k,frequency A (k+1))

theorem lead_of (h : Congruent A B) (k) : leadPair k B=leadPair k A :=
  Prod.ext (h.frequencies _) (h.frequencies _)

theorem unique_of_one (a : Catalogue T k 1)
    (x : Optimal A k) (y : Optimal B k) : Congruent A B := by
  obtain ⟨i,g,_⟩ := (a.2.2 _).mp x
  obtain ⟨j,h,_⟩ := (a.2.2 _).mp y
  have e : i=j := Fin.ext (by have := a.1;omega)
  subst j
  exact g.symm.trans h

def key3 (i : Fin 4) : ℕ × ℕ :=
  [(14,30),(16,52),(24,20),(14,44)].get i

theorem keyed3 (i : Fin 4) :
    leadPair 3 (bests3.get i).toFinset=key3 i := by
  rcases (show ∀ t : Fin 4, t=0 ∨ t=1 ∨ t=2 ∨ t=3 by decide +kernel) i with
    rfl|rfl|rfl|rfl
  · change leadPair 3 best3_0.toFinset=key3 0
    rw [leadPair,best3_0_checked.bins,best3_0_checked.bins]
    rfl
  · change leadPair 3 best3_1.toFinset=key3 1
    rw [leadPair,best3_1_checked.bins,best3_1_checked.bins]
    rfl
  · change leadPair 3 best3_2.toFinset=key3 2
    rw [leadPair,best3_2_checked.bins,best3_2_checked.bins]
    rfl
  · change leadPair 3 best3_3.toFinset=key3 3
    rw [leadPair,best3_3_checked.bins,best3_3_checked.bins]
    rfl

def key4 (i : Fin 8) : ℕ × ℕ :=
  [(30,62),(44,100),(30,62),(64,64),(56,188),(40,152),(30,92),(56,120)].get i

theorem keyed4 (i : Fin 8) :
    leadPair 4 (bests4.get i).toFinset=key4 i := by
  rcases (show ∀ t : Fin 8, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change leadPair 4 best4_0.toFinset=key4 0
    rw [leadPair,best4_0_checked.bins,best4_0_checked.bins]
    rfl
  · change leadPair 4 best4_1.toFinset=key4 1
    rw [leadPair,best4_1_checked.bins,best4_1_checked.bins]
    rfl
  · change leadPair 4 best4_2.toFinset=key4 2
    rw [leadPair,best4_2_checked.bins,best4_2_checked.bins]
    rfl
  · change leadPair 4 best4_3.toFinset=key4 3
    rw [leadPair,best4_3_checked.bins,best4_3_checked.bins]
    rfl
  · change leadPair 4 best4_4.toFinset=key4 4
    rw [leadPair,best4_4_checked.bins,best4_4_checked.bins]
    rfl
  · change leadPair 4 best4_5.toFinset=key4 5
    rw [leadPair,best4_5_checked.bins,best4_5_checked.bins]
    rfl
  · change leadPair 4 best4_6.toFinset=key4 6
    rw [leadPair,best4_6_checked.bins,best4_6_checked.bins]
    rfl
  · change leadPair 4 best4_7.toFinset=key4 7
    rw [leadPair,best4_7_checked.bins,best4_7_checked.bins]
    rfl

theorem early_rigidity (a : 1 ≤ k) (b : k ≤ 3)
    (x : Optimal A k) (y : Optimal B k) (e : leadPair k A=leadPair k B) :
    Congruent A B := by
  rcases show k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl
  · exact unique_of_one catalogue1 x y
  · exact unique_of_one catalogue2 x y
  obtain ⟨i,g,_⟩ := (catalogue3.2.2 _).mp x
  obtain ⟨j,h,_⟩ := (catalogue3.2.2 _).mp y
  rw [lead_of g,lead_of h,keyed3,keyed3] at e
  have l : ∀ i j, key3 i=key3 j → i=j := by decide +kernel
  have w := l i j e
  subst j
  exact g.symm.trans h

def twins (A B : Finset Pt) : Prop :=
  Congruent best4_0.toFinset A ∧ Congruent best4_2.toFinset B

theorem identify4 (x : Optimal A 4) (y : Optimal B 4)
    (e : leadPair 4 A=leadPair 4 B) :
    Congruent A B ∨ twins A B ∨ twins B A := by
  obtain ⟨i,g,_⟩ := (catalogue4.2.2 _).mp x
  obtain ⟨j,h,_⟩ := (catalogue4.2.2 _).mp y
  rw [lead_of g,lead_of h,keyed4,keyed4] at e
  have l : ∀ i j, key4 i=key4 j → i=j ∨ (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) := by decide +kernel
  rcases l i j e with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (g.symm.trans h)
  · exact Or.inr (Or.inl ⟨g,h⟩)
  exact Or.inr (Or.inr ⟨h,g⟩)

theorem twin_pair :
    JointOptimal best4_0.toFinset 4 ∧ JointOptimal best4_2.toFinset 4 ∧
    ¬ Congruent best4_0.toFinset best4_2.toFinset ∧
    ∀ j, frequency best4_0.toFinset j=frequency best4_2.toFinset j := by
  refine ⟨double4.2.2.1 _ (List.get_mem jointBests4 ⟨0,by decide⟩),
    double4.2.2.1 _ (List.get_mem jointBests4 ⟨1,by decide⟩),?_,fun j =>
      (best4_0_checked.bins j).trans (best4_2_checked.bins j).symm⟩
  intro e
  have h : mark2 (bests4.get ⟨0,by decide⟩)=mark2 (bests4.get ⟨2,by decide⟩) := e.invariant
  have f := (distinct4.getElem_inj_iff (i:=0) (j:=2) (hi:=by decide) (hj:=by decide)).mp
  exact (by decide : (0 : ℕ) ≠ 2) (f (by simpa using h))

theorem twins_eq (e : twins A B) (i) : frequency A i=frequency B i :=
  (e.1.frequencies _).trans ((twin_pair.2.2.2 i).trans (e.2.frequencies _).symm)

theorem leading_complete (a : 1 ≤ k) (b : k ≤ 4) (x : Optimal A k) (y : Optimal B k) :
    (∀ j, frequency A j=frequency B j) ↔ leadPair k A=leadPair k B := by
  refine ⟨fun p => Prod.ext (p _) (p _),fun e i => ?_⟩
  rcases show k ≤ 3 ∨ k=4 by omega with w|rfl
  · exact ((early_rigidity a w x y e).frequencies i).symm
  rcases identify4 x y e with g|g|g
  · exact (g.frequencies i).symm
  · exact twins_eq g i
  exact (twins_eq g i).symm

end Hex.Honey.Grow
