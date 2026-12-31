import TripleCompress

/-! Two separate counts. The number of selected edges is bounded by
weighted interpolation. A star through a cover vertex has at most
K-|T| neighbours outside the protected support. -/
namespace Screening.Hits
open Finset Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {A G : Fam α} {T X : Finset α}
  {z : Finset α → α} {I : Finset α → Finset α} {K M : ℕ}

theorem Cut.marks_bound [Fintype α] (c : Cut A z I T X K) (ht : 0<T.card)
    (env : ∀ m : ℕ, 1≤m → m≤K-T.card → m * capacity T.card (K-m) ≤ M) :
    A.card ≤ M := by
  let b := fun i => K - mass A I i
  have test : Test (A.image I) b := by
    intro i p
    obtain ⟨C,sm,_,dis,hit⟩ := c.compress p
    exact ⟨C,Nat.le_sub_of_add_le sm,dis,hit⟩
  rw [mass_sum A I]
  apply pack_pairs ht c.cover test
  intro i p
  obtain ⟨C,_,cap,_⟩ := c.compress p
  exact env _ (mass_pos p) (by omega)

def outsideStar (E : Fam α) (X : Finset α) (u : α) :=
  (supp E \ X).filter (fun v => ({u,v} : Finset α) ∈ E)

theorem Cut.star (c : Cut A z I T X K) (u : α) :
    (outsideStar (A.image I) X u).card ≤ K-T.card := by
  let Y := outsideStar (A.image I) X u
  rcases Y.eq_empty_or_nonempty with h | ⟨v,vm⟩
  · change Y.card ≤ _
    rw [h,card_empty]
    exact Nat.zero_le _
  have p := (mem_filter.mp vm).2
  obtain ⟨C,_,cap,d,hit⟩ := c.compress p
  have n : u ∉ C := disjoint_left.mp d (mem_insert_self ..)
  have s : Y ⊆ insert v (C \ X) := by
    intro w m
    by_cases eq : w=v
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨x,mw⟩ := mem_filter.mp m
    have wu : w ≠ u := by
      rintro rfl
      have t := (c.cover _ mw).1
      simp at t
    have ne : ({u,w} : Finset α) ≠ {u,v} := by
      intro a
      have q : w ∈ ({u,v} : Finset α) := a ▸ (show w ∈ ({u,w} : Finset α) by simp)
      simp [wu,eq] at q
    obtain ⟨a,ac,aw⟩ := hit _ mw ne
    have aw' := mem_singleton.mp ((mem_insert.mp aw).resolve_left (fun h => n (h ▸ ac)))
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨aw' ▸ ac,(mem_sdiff.mp x).2⟩)
  have y := (card_le_card s).trans (card_insert_le _ _)
  have t := mass_pos p
  change Y.card ≤ _
  omega

theorem starCover (h : PairCover G T) (sub : T ⊆ X) :
    supp G \ X ⊆ T.biUnion (outsideStar G X) := by
  intro v m
  obtain ⟨a,n⟩ := mem_sdiff.mp m
  obtain ⟨e,em,ve⟩ := mem_biUnion.mp a
  obtain ⟨size,u,ut,ue⟩ := h e em
  have uv : u ≠ v := fun eq => n (eq ▸ sub ut)
  have s : ({u,v} : Finset α) ⊆ e := by
    intro w wm
    rcases mem_insert.mp wm with rfl | wm
    · exact ue
    · exact (mem_singleton.mp wm).symm ▸ ve
  have eq : ({u,v} : Finset α) = e := eq_of_subset_of_card_le s (by simp [size,uv])
  exact mem_biUnion.mpr ⟨u,ut,mem_filter.mpr ⟨m,eq.symm ▸ em⟩⟩

theorem Cut.outside_bound (c : Cut A z I T X K) (sub : T ⊆ X) :
    (supp (A.image I) \ X).card ≤ T.card * (K-T.card) :=
  (card_le_card (starCover c.cover sub)).trans
    (card_biUnion_le_card_mul _ _ _ (fun u _ => c.star u))

theorem compressed_support [Fintype α] (r : Ranked G 3) (h : Meets G T)
    (ht : 0 < T.card) (sub : T ⊆ X) (tag : Tagged G (K-1)) (top : T.card ≤ K)
    (prot : ∀ e ∈ G, ¬e ⊆ X → ∀ B : Finset α, Meets (G.erase e) B →
      T.card ≤ (B ∩ X).card)
    (env : ∀ m : ℕ, 1≤m → m≤K-T.card → m * capacity T.card (K-m) ≤ M) :
    (supp G).card ≤ X.card + M + T.card * (K-T.card) := by
  obtain ⟨A,z,I,c,u⟩ := selection r h ht sub tag top prot
  have a := c.marks_bound ht env
  have b := c.outside_bound sub
  have cover : supp G \ X ⊆ A.image z ∪ (supp (A.image I) \ X) := by
    intro v vm
    rcases mem_union.mp (c.union (u vm)) with m | m
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_sdiff.mpr ⟨m,(mem_sdiff.mp vm).2⟩)
  have d := (card_le_card cover).trans (card_union_le _ _)
  have i : (A.image z).card ≤ A.card := card_image_le
  have f := card_sdiff_add_card_inter (supp G) X
  have g : (supp G ∩ X).card ≤ X.card := card_le_card inter_subset_right
  omega

end Screening.Hits
