import PackMove

/-! Reachability in the graph of single exchanges. Only an edge and
one leaving vertex change at each step. -/
namespace Screening.Packing
open Finset Screening.Pairs Screening.Hits
open scoped Classical
variable {α : Type} [LinearOrder α]
  {G A O : Fam α} {P : Finset α} {w x y : α} {k c : ℕ}

inductive Walk (G O : Fam α) (w : α) (k : ℕ) : Fam α → α → Prop where
  | start : Walk G O w k O w
  | swap {A : Fam α} {x y : α} {P : Finset α} :
    Walk G O w k A x → Step G A P x y k → Walk G O w k (shift A P x y) y

structure Base (G O : Fam α) (w : α) (k c : ℕ) : Prop where
  best : Best G O k c
  fresh : w ∉ supp O
  present : w ∈ supp G
  large : 2 ≤ c
  sizes : ∀ e ∈ G, e.card=k+1

theorem Base.at_state (b : Base G O w k c) (p : Walk G O w k A x) :
    Best G A k c ∧ x ∉ supp A ∧ (∀ z, 2≤degree A z ↔ 2≤degree O z) := by
  have hc : 1≤c := Nat.le_trans (by decide) b.large
  induction p with
  | start => exact ⟨b.best,b.fresh,fun _ => Iff.rfl⟩
  | swap _ s ih =>
    obtain ⟨v,n⟩ := s.move ih.1 hc
    exact ⟨v,n,fun z => (s.stable ih.1 hc z).trans (ih.2.2 z)⟩

noncomputable def moving (G O : Fam α) (w : α) (k : ℕ) : Finset α := by
  classical
  exact (supp G).filter (fun x => ∃ A, Walk G O w k A x)

theorem Base.begin_at (b : Base G O w k c) : w ∈ moving G O w k := by
  classical
  exact mem_filter.mpr ⟨b.present,O,Walk.start⟩

theorem Base.low (b : Base G O w k c) (u : x ∈ moving G O w k) : degree O x≤1 := by
  obtain ⟨A,p⟩ := (mem_filter.mp u).2
  obtain ⟨_,v,d⟩ := b.at_state p
  have h := d x
  rw [out_zero v] at h
  omega

theorem Base.high (b : Base G O w k c) (p : Walk G O w k A x)
    (sz : P.card=k) (m : insert x P ∈ G) : ∀ z ∈ P, 2≤degree O z := by
  obtain ⟨a,v,d⟩ := b.at_state p
  have eq := a.saturated (by have := b.large;omega) v sz m
  intro z u
  apply (d z).mp
  unfold degree
  have rel : cone A P ⊆ cone A {z} := by
    intro e h
    obtain ⟨q,r⟩ := mem_cone.mp h
    exact mem_cone.mpr ⟨q,singleton_subset_iff.mpr (r u)⟩
  exact b.large.trans (eq.ge.trans (card_le_card rel))

theorem Base.unchanged (b : Base G O w k c) (p : Walk G O w k A x)
    (high : ∀ z ∈ P, 2≤degree O z) : (cone A P).card=(cone O P).card := by
  have hc : 1≤c := Nat.le_trans (by decide) b.large
  induction p with
  | start => rfl
  | @swap A x y Q g s ih =>
    obtain ⟨a,v,d⟩ := b.at_state g
    have n : x ∉ P := by
      intro u
      have h := (d x).mpr (high x u)
      rw [out_zero v] at h
      omega
    have m : y ∉ P := by
      intro u
      have h := (d y).mpr (high y u)
      rw [s.drops a hc] at h
      omega
    exact (s.drift P n m).trans ih

theorem Base.always (b : Base G O w k c) (p : Walk G O w k A x)
    {e : Finset α} (o : e ∈ O) (h : ∀ z ∈ e, z ∉ moving G O w k) :
    e ∈ A := by
  induction p with
  | start => exact o
  | @swap A x y P g s ih =>
    have ym : y ∈ supp G :=
      mem_support.mpr ⟨_,(b.at_state g).1.sub s.inside,mem_insert_self ..⟩
    have un : e ≠ insert y P := by
      rintro rfl
      exact h y (mem_insert_self ..) (mem_filter.mpr ⟨ym,_,Walk.swap g s⟩)
    exact mem_insert_of_mem (mem_erase.mpr ⟨un,ih⟩)

theorem extension {e : Finset α} (s : P ⊆ e) (e1 : e.card=k+1) (p : P.card=k) :
    ∃ y ∉ P, e=insert y P := by
  obtain ⟨v,q,n⟩ := exists_mem_notMem_of_card_lt_card (show P.card<e.card by omega)
  refine ⟨v,n,(eq_of_subset_of_card_le (insert_subset q s) ?_).symm⟩
  rw [card_insert_of_notMem n];omega

/-- Every original edge extending this face carries a moving vertex. -/
theorem Base.active (b : Base G O w k c) (p : Walk G O w k A x)
    (sz : P.card=k) (m : insert x P ∈ G) :
    (cone O P).card=c ∧ (∀ z ∈ P, z ∉ moving G O w k) ∧
      ∀ f ∈ cone O P, ∃ y ∈ moving G O w k, y ∉ P ∧ f=insert y P := by
  obtain ⟨a,v,_⟩ := b.at_state p
  have high := b.high p sz m
  have n : ∀ z ∈ P, z ∉ moving G O w k := by
    intro z u h
    have := high z u
    have := b.low h
    omega
  refine ⟨(b.unchanged p high).symm.trans
    (a.saturated (by have := b.large;omega) v sz m),n,?_⟩
  intro f h
  obtain ⟨o,s⟩ := mem_cone.mp h
  have i := b.best.sub o
  obtain ⟨y,yn,rfl⟩ := extension s (b.sizes _ i) sz
  refine ⟨y,?_,yn,rfl⟩
  by_contra nm
  have q : insert y P ∈ A := by
    apply b.always p o
    intro z u
    rcases mem_insert.mp u with rfl | t
    · exact nm
    · exact n _ t
  have step : Step G A P x y k := ⟨sz,q,v,m,yn⟩
  exact nm (mem_filter.mpr ⟨mem_support.mpr ⟨_,i,mem_insert_self ..⟩,_,Walk.swap p step⟩)

end Screening.Packing
