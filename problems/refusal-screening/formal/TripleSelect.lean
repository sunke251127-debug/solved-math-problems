import HitDual
import PlanePairs

/-! Compression of a rank-at-most-three hypergraph above a protected
support X. A two-point edge keeps its private point as the second
coordinate of the pair. The protected support can require any number
of witness slots, including zero for a specified cover. It need not be padded with new labels. -/
namespace Screening.Hits
open Finset Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {A G : Fam α} {T X : Finset α}
  {z : Finset α → α} {I : Finset α → Finset α} {K : ℕ}

structure Cut (A : Fam α) (z : Finset α → α) (I : Finset α → Finset α)
    (T X : Finset α) (K : ℕ) (reserve : ℕ := T.card) : Prop where
  point : ∀ e ∈ A, z e ∈ e ∧ z e ∉ X
  unique : ∀ e ∈ A, ∀ f ∈ A, z e ∈ f → e=f
  size : ∀ e ∈ A, (I e).card = 2
  inner : ∀ e ∈ A, I e ⊆ e
  outer : ∀ e ∈ A, ∀ x ∈ e, x ≠ z e → x ∈ I e
  touch : ∀ e ∈ A, ∃ u ∈ T, u ∈ I e
  localHit : ∀ e ∈ A, ∃ B : Finset α, B.card < K ∧ reserve ≤ (B ∩ X).card ∧
    Disjoint e B ∧ Meets (A.erase e) B

theorem Cut.inj {reserve : ℕ} (c : Cut A z I T X K reserve) : Set.InjOn z A := by
  intro e m f p n
  exact c.unique e m f p (n.symm ▸ (c.point f p).1)

theorem Cut.cover {reserve : ℕ} (c : Cut A z I T X K reserve) : PairCover (A.image I) T := by
  intro i h
  obtain ⟨e,m,rfl⟩ := mem_image.mp h
  exact ⟨c.size e m,c.touch e m⟩

theorem Cut.union {reserve : ℕ} (c : Cut A z I T X K reserve) :
    supp A ⊆ A.image z ∪ supp (A.image I) := by
  intro u p
  obtain ⟨e,m,w⟩ := mem_biUnion.mp p
  by_cases h : u=z e
  · exact mem_union_left _ (mem_image.mpr ⟨e,m,h.symm⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨I e,mem_image_of_mem I m,c.outer e m u w h⟩)

theorem selectSubfamily (reserve : ℕ) (r : Ranked G 3) (h : Meets G T) (ht : 0 < T.card)
    (sub : T ⊆ X) (tag : Tagged G (K-1)) (top : T.card ≤ K)
    (prot : ∀ e ∈ G, ¬e ⊆ X → ∀ B : Finset α, Meets (G.erase e) B →
      reserve ≤ (B ∩ X).card) :
    ∃ (A : Fam α) (z : Finset α → α) (I : Finset α → Finset α),
      Cut A z I T X K reserve ∧ supp G \ X ⊆ supp A ∧ A ⊆ G := by
  classical
  obtain ⟨u,um⟩ := Finset.card_pos.mp ht
  haveI : Nonempty α := ⟨u⟩
  let Y := supp G \ X
  let P := G.powerset.filter (fun A => Y ⊆ supp A)
  have start : G ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,sdiff_subset⟩
  obtain ⟨A,ap,mn⟩ := P.exists_min_image card ⟨G,start⟩
  have ag := mem_powerset.mp (mem_filter.mp ap).1
  have cov := (mem_filter.mp ap).2
  have point : ∀ e ∈ A, ∃ x ∈ e, x ∉ X ∧ ∀ f ∈ A, x ∈ f → e=f := by
    intro e m
    have bad : ¬ Y ⊆ supp (A.erase e) := by
      intro sub'
      have ae : A.erase e ∈ P := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans ag), sub'⟩
      exact (card_erase_lt_of_mem m).not_ge (mn _ ae)
    obtain ⟨x,xm,xn⟩ := Finset.not_subset.mp bad
    obtain ⟨f,p,w⟩ := mem_biUnion.mp (cov xm)
    have un : ∀ g ∈ A, x ∈ g → e=g := by
      intro g gm gx
      by_contra ne
      exact xn (mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨Ne.symm ne,gm⟩,gx⟩)
    exact ⟨x,(un f p w).symm ▸ w,(mem_sdiff.mp xm).2,un⟩
  choose! z zm zx zu using point
  let I := fun e : Finset α => if e.card=2 then e else e.erase (z e)
  have out : ∀ e ∈ A, ∀ x ∈ e, x ≠ z e → x ∈ I e := by
    intro e _ x xm n
    unfold I
    split
    · exact xm
    · exact mem_erase.mpr ⟨n,xm⟩
  refine ⟨A,z,I,⟨fun e m => ⟨zm e m,zx e m⟩,zu,?_,?_,out,?_,?_⟩,cov,ag⟩
  · intro e m
    obtain ⟨v,ve,vt⟩ := h e (ag m)
    have n : v ≠ z e := fun eq => zx e m (eq ▸ sub vt)
    have two : 2 ≤ e.card := by
      have a : ({v,z e} : Finset α) ⊆ e := by
        intro x q
        rcases mem_insert.mp q with rfl | q
        · exact ve
        · exact (mem_singleton.mp q).symm ▸ zm e m
      simpa [n] using card_le_card a
    have rc := r e (ag m)
    unfold I
    split
    · assumption
    · rw [card_erase_of_mem (zm e m)]
      omega
  · intro e _
    unfold I
    split
    · exact Subset.rfl
    · exact erase_subset _ _
  · intro e m
    obtain ⟨v,ve,vt⟩ := h e (ag m)
    exact ⟨v,vt,out e m v ve (fun eq => zx e m (eq ▸ sub vt))⟩
  · intro e m
    obtain ⟨B,bc,dis,test⟩ := tag e (ag m)
    have n : ¬e ⊆ X := fun a => zx e m (a (zm e m))
    refine ⟨B,by omega,prot e (ag m) n B test,dis,test.down ?_⟩
    intro f fm
    exact mem_erase.mpr ⟨(mem_erase.mp fm).1,ag (mem_erase.mp fm).2⟩

theorem selectionWith (reserve : ℕ) (r : Ranked G 3) (h : Meets G T) (ht : 0 < T.card)
    (sub : T ⊆ X) (tag : Tagged G (K-1)) (top : T.card ≤ K)
    (prot : ∀ e ∈ G, ¬e ⊆ X → ∀ B : Finset α, Meets (G.erase e) B →
      reserve ≤ (B ∩ X).card) :
    ∃ (A : Fam α) (z : Finset α → α) (I : Finset α → Finset α),
      Cut A z I T X K reserve ∧ supp G \ X ⊆ supp A := by
  obtain ⟨A,z,I,c,u,_⟩ := selectSubfamily reserve r h ht sub tag top prot
  exact ⟨A,z,I,c,u⟩

theorem selection (r : Ranked G 3) (h : Meets G T) (ht : 0 < T.card)
    (sub : T ⊆ X) (tag : Tagged G (K-1)) (top : T.card ≤ K)
    (prot : ∀ e ∈ G, ¬e ⊆ X → ∀ B : Finset α, Meets (G.erase e) B →
      T.card ≤ (B ∩ X).card) :
    ∃ (A : Fam α) (z : Finset α → α) (I : Finset α → Finset α),
      Cut A z I T X K ∧ supp G \ X ⊆ supp A :=
  selectionWith T.card r h ht sub tag top prot

end Screening.Hits
