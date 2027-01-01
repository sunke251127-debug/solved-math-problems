import ObserveTwins

namespace Screening.Observation
open Finset
variable {ι V : Type} [DecidableEq ι] {F P : Finset ι} {k : ℕ} {a b : ι}
  {e : (ι → Bool) → V → Bool} {S : Finset V} {c : Bool}

omit [DecidableEq ι] in
theorem constant_test (c : Bool)
    (l : ∀ i ∈ S, constant_on (fun x => e x i)) :
    (∀ x, asks S c (e x)) ∨ (∀ x, ¬asks S c (e x)) := by
  by_cases p : ∀ x, asks S c (e x)
  · exact .inl p
  right
  intro x ok
  apply p
  intro y i hi
  obtain ⟨v,u⟩ := l i hi
  exact (u y).trans ((u x).symm.trans (ok i hi))

theorem fixed_step (dis : Disjoint F P) (h : balanced F k) (l : allLegal F P e)
    (z : ∀ i ∈ S, constant_on (fun x => e x i)) :
    step F P k e S c := by
  exact ⟨F,P,k,id,dis,h,l,Nat.le_succ _,fun _ hx => hx,fun _ hi => ⟨hi,fun _ => rfl⟩,
    constant_test c z⟩

theorem single_step (dis : Disjoint F P) (h : balanced F k) (l : allLegal F P e)
    (ha : a ∈ F) (z : ∀ i ∈ S, constant_on (fun x => e x i) ∨ ∀ x, e x i=x a) :
    step F P k e S c := by
  obtain ⟨v,j,r,w⟩ := majority ha h
  have ap := disjoint_left.mp dis ha
  refine ⟨F.erase a,P,j,fun x => put x a v,dis.mono_left (erase_subset _ _),r,?_,?_,?_,?_,?_⟩
  · simpa only [erase_eq_of_notMem ap] using freeze_legal l a v
  · have d := card_erase_add_one ha
    unfold price
    omega
  · intro x hx
    rw [mass_set ha,hx,← w]
  · intro i hi
    rcases mem_union.mp hi with u|u
    · exact ⟨mem_union_left _ (mem_erase.mp u).2,fun x => put_else _ _ (mem_erase.mp u).1⟩
    exact ⟨mem_union_right _ u,fun x => put_else _ _ (fun p => ap (p ▸ u))⟩
  apply constant_test c (e := e ∘ (fun x => put x a v))
  intro i hi
  rcases z i hi with ⟨b,hb⟩|p
  · exact ⟨b,fun x => hb _⟩
  exact ⟨v,fun x => (p _).trans (put_self _ _ _)⟩

theorem reply (dis : Disjoint F P) (h : balanced F k) (l : allLegal F P e)
    (S : Finset V) (c : Bool) : step F P k e S c := by
  by_cases z : ∀ i ∈ S, constant_on (fun x => e x i) ∨ ∃ a ∈ F, ∀ x, e x i=x a
  · by_cases f : ∀ i ∈ S, constant_on (fun x => e x i)
    · exact fixed_step dis h l f
    apply Classical.byContradiction
    intro bad
    apply f
    intro i hi
    rcases z i hi with g|⟨a,ha,u⟩
    · exact g
    apply False.elim
    apply bad
    apply single_step dis h l ha
    intro j hj
    rcases z j hj with g|⟨b,hb,v⟩
    · exact .inl g
    by_cases q : a=b
    · subst b
      exact .inr v
    exfalso
    apply bad
    apply twin_step dis h l ha hb q
    intro x ok
    have r := ok i hi
    have t := ok j hj
    rw [u,put_else _ _ q] at r
    rw [v,put_self,r] at t
    cases c <;> simp at t
  apply Classical.byContradiction
  intro bad
  apply z
  intro i hi
  rcases l i with a|⟨a,ha,u⟩|⟨a,ha,u⟩|w
  · exact .inl a
  · exfalso
    apply bad
    apply free_step dis h l ha (!c)
    intro x ok
    have t := (u (put x a (!c))).symm.trans (ok i hi)
    rw [put_self] at t
    cases c <;> simp at t
  · exfalso
    apply bad
    apply free_step dis h l ha c
    intro x ok
    have t := (u (put x a c)).symm.trans (ok i hi)
    rw [put_self] at t
    cases c <;> simp at t
  exact .inr w

end Screening.Observation
