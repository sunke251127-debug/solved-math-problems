import ObserveWeight

namespace Screening.Observation
open Finset
variable {ι V : Type} [DecidableEq ι] {F P : Finset ι} {k : ℕ} {a b : ι}
  {e : (ι → Bool) → V → Bool} {S : Finset V} {c : Bool}

def step (F P : Finset ι) (k : ℕ) (e : (ι → Bool) → V → Bool)
    (S : Finset V) (c : Bool) :=
  ∃ F' P' : Finset ι, ∃ j : ℕ, ∃ L : (ι → Bool) → ι → Bool,
    Disjoint F' P' ∧ balanced F' j ∧ allLegal F' P' (e ∘ L) ∧
    price F P ≤ price F' P'+1 ∧
    (∀ x, mass F' x=j → mass F (L x)=k) ∧
    (∀ i ∈ F' ∪ P', i ∈ F ∪ P ∧ ∀ x, L x i=x i) ∧
    ((∀ x, asks S c (e (L x))) ∨ (∀ x, ¬asks S c (e (L x))))

def constant_on (f : (ι → Bool) → Bool) : Prop := ∃ c, ∀ x, f x=c

theorem freeze_legal (h : allLegal F P e) (a : ι) (v : Bool) :
    allLegal (F.erase a) (P.erase a) (e ∘ (fun x => put x a v)) := by
  intro i
  rcases h i with ⟨u,hu⟩ | ⟨j,hj,r⟩ | ⟨j,hj,r⟩ | ⟨j,hj,r⟩
  · exact .inl ⟨u,fun x => hu _⟩
  · by_cases z : j=a
    · subst j
      exact .inl ⟨v,fun x => (r _).trans (put_self _ _ _)⟩
    exact .inr (.inl ⟨j,mem_erase.mpr ⟨z,hj⟩,fun x => (r _).trans (put_else _ _ z)⟩)
  · by_cases z : j=a
    · subst j
      exact .inl ⟨!v,fun x => (r _).trans (congrArg Bool.not (put_self _ _ _))⟩
    exact .inr (.inr (.inl ⟨j,mem_erase.mpr ⟨z,hj⟩,
      fun x => (r _).trans (congrArg Bool.not (put_else _ _ z))⟩))
  by_cases z : j=a
  · subst j
    exact .inl ⟨v,fun x => (r _).trans (put_self _ _ _)⟩
  exact .inr (.inr (.inr ⟨j,mem_erase.mpr ⟨z,hj⟩,fun x => (r _).trans (put_else _ _ z)⟩))

theorem free_step (dis : Disjoint F P) (h : balanced F k) (l : allLegal F P e)
    (ha : a ∈ P) (v : Bool) (fail : ∀ x, ¬ asks S c (e (put x a v))) :
    step F P k e S c := by
  have z : a ∉ F := fun u => disjoint_left.mp dis u ha
  refine ⟨F,P.erase a,k,fun x => put x a v,dis.mono_right (erase_subset _ _),h,?_,?_,
    ?_,?_,.inr fail⟩
  · simpa only [erase_eq_of_notMem z] using freeze_legal l a v
  · have w := card_erase_add_one ha
    unfold price
    omega
  · intro x hx
    rw [← hx]
    exact mass_more fun i hi => put_else _ _ (fun w => z (w ▸ hi))
  intro i hi
  rcases mem_union.mp hi with u|u
  · exact ⟨mem_union_left _ u,fun x => put_else _ _ (fun w => z (w ▸ u))⟩
  exact ⟨mem_union_right _ (mem_erase.mp u).2,fun x => put_else _ _ (mem_erase.mp u).1⟩

end Screening.Observation
