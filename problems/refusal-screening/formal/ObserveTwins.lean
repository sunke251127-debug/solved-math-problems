import ObserveFreeze

namespace Screening.Observation
open Finset
variable {ι V : Type} [DecidableEq ι] {F P : Finset ι} {k : ℕ} {a b : ι}
  {e : (ι → Bool) → V → Bool} {S : Finset V} {c : Bool}

theorem twin_legal (h : allLegal F P e) (hb : b ∉ P) (a : ι) :
    allLegal ((F.erase b).erase a) (insert a P) (e ∘ (fun x => put x b (!x a))) := by
  intro i
  rcases h i with ⟨u,hu⟩ | ⟨j,hj,r⟩ | ⟨j,hj,r⟩ | ⟨j,hj,r⟩
  · exact .inl ⟨u,fun x => hu _⟩
  · have g : j ≠ b := fun v => hb (v ▸ hj)
    exact .inr (.inl ⟨j,mem_insert_of_mem hj,fun x => (r _).trans (put_else _ _ g)⟩)
  · have g : j ≠ b := fun v => hb (v ▸ hj)
    exact .inr (.inr (.inl ⟨j,mem_insert_of_mem hj,
      fun x => (r _).trans (congrArg Bool.not (put_else _ _ g))⟩))
  by_cases z : j=b
  · subst j
    exact .inr (.inr (.inl ⟨a,mem_insert_self _ _,fun x => (r _).trans (put_self _ _ _)⟩))
  by_cases v : j=a
  · subst j
    exact .inr (.inl ⟨a,mem_insert_self _ _,fun x => (r _).trans (put_else _ _ z)⟩)
  exact .inr (.inr (.inr ⟨j,mem_erase.mpr ⟨v,mem_erase.mpr ⟨z,hj⟩⟩,
    fun x => (r _).trans (put_else _ _ z)⟩))

theorem twin_step (dis : Disjoint F P) (h : balanced F k) (l : allLegal F P e)
    (ha : a ∈ F) (hb : b ∈ F) (ne : a ≠ b)
    (fail : ∀ x, ¬ asks S c (e (put x b (!x a)))) :
    step F P k e S c := by
  have ap := disjoint_left.mp dis ha
  have bp := disjoint_left.mp dis hb
  obtain ⟨u,w⟩ := twin_weight ha hb ne h
  refine ⟨(F.erase b).erase a,insert a P,k-1,fun x => put x b (!x a),?_,u,
    twin_legal l bp a,?_,?_,?_,.inr fail⟩
  · refine disjoint_left.mpr ?_
    intro i hi h'
    obtain ⟨m,p⟩ := mem_erase.mp hi
    exact (mem_insert.mp h').elim m (disjoint_left.mp dis (mem_erase.mp p).2)
  · have d := twin_size ha hb ne
    unfold price
    rw [card_insert_of_notMem ap]
    omega
  · intro x hx
    rw [twin_mass ha hb ne,hx,w]
  intro i hi
  rcases mem_union.mp hi with q|q
  · obtain ⟨n,p⟩ := mem_erase.mp (mem_erase.mp q).2
    exact ⟨mem_union_left _ p,fun x => put_else _ _ n⟩
  rcases mem_insert.mp q with z|z
  · subst i
    exact ⟨mem_union_left _ ha,fun x => put_else _ _ ne⟩
  exact ⟨mem_union_right _ z,fun x => put_else _ _ (fun p => bp (p ▸ z))⟩

end Screening.Observation
