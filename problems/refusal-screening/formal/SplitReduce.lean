import TripleSharp

/-! A prescribed transversal survives the compression.  The vertex set in
the score includes T even if some of its elements have become isolated.
A selected two-point edge can retain its own mark as one of the two
coordinates.  In that case the count remains an upper bound. -/
namespace Screening.Split
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {H E : Fam α} {T : Finset α} {K : ℕ}

def Score (E : Fam α) (T : Finset α) (m : Finset α → ℕ) :=
  T.card + (supp E \ T).card + ∑ e ∈ E, m e

structure Covered (E : Fam α) (T : Finset α) (m : Finset α → ℕ) (K : ℕ) : Prop where
  shape : PairCover E T
  positive : ∀ e ∈ E, 1 ≤ m e
  tests : ∀ e ∈ E, ∃ C : Finset α, C.card + m e ≤ K ∧ Disjoint e C ∧ Meets (E.erase e) C

theorem reduceWitness [Fintype α] (r : Ranked H 3) (tmin : Minimum H T)
    (ht : 0 < T.card) (top : T.card ≤ K) :
    ∃ (G A : Fam α) (z : Finset α → α) (I : Finset α → Finset α),
      Keeps G H (K-1) ∧ Tagged G (K-1) ∧ A ⊆ G ∧ Cut A z I T T K 0 ∧
      Covered (A.image I) T (mass A I) K ∧ (supp G).card ≤ Score (A.image I) T (mass A I) := by
  obtain ⟨G,g,tag⟩ := thin H (K-1)
  have q := tmin.keep g (by omega)
  have rg : Ranked G 3 := fun e p => r e (g.1 p)
  obtain ⟨A,z,I,c,u,ag⟩ := selectSubfamily 0 rg q.1 ht (Subset.refl T) tag top
    (fun _ _ _ _ _ => Nat.zero_le _)
  refine ⟨G,A,z,I,g,tag,ag,c,⟨c.cover,fun _ p => mass_pos p,?_⟩,?_⟩
  · intro e p
    obtain ⟨C,cost,_,dis,hits⟩ := c.compress p
    refine ⟨C,cost,dis,?_⟩
    intro f fm
    obtain ⟨ne,m⟩ := mem_erase.mp fm
    obtain ⟨a,am,af⟩ := hits f m ne
    exact ⟨a,af,am⟩
  · have outside : supp G \ T ⊆ A.image z ∪ (supp (A.image I) \ T) := by
      intro v vm
      rcases mem_union.mp (c.union (u vm)) with m | m
      · exact mem_union_left _ m
      · exact mem_union_right _ (mem_sdiff.mpr ⟨m,(mem_sdiff.mp vm).2⟩)
    have a := (card_le_card outside).trans (card_union_le _ _)
    have b : (A.image z).card ≤ A.card := card_image_le
    have d := card_sdiff_add_card_inter (supp G) T
    have f : (supp G ∩ T).card ≤ T.card := card_le_card inter_subset_right
    have w := mass_sum A I
    unfold Score
    omega

theorem reduce [Fintype α] (r : Ranked H 3) (tmin : Minimum H T)
    (ht : 0 < T.card) (top : T.card ≤ K) :
    ∃ (E : Fam α) (m : Finset α → ℕ), Covered E T m K ∧
      (unionMin H K).card ≤ Score E T m := by
  obtain ⟨G,A,z,I,g,_,_,_,c,u⟩ := reduceWitness r tmin ht top
  have cap := keepSupp g
  rw [Nat.sub_add_cancel (show 1 ≤ K by omega)] at cap
  exact ⟨_,_,c,(card_le_card cap).trans u⟩

theorem liftBound [Fintype α] (r : Ranked H 3) (tmin : Minimum H T)
    (ht : 0 < T.card) (top : T.card ≤ K) (M : ℕ)
    (graph : ∀ (G : Fam α) (m : Finset α → ℕ), Covered G T m K → Score G T m ≤ M) :
    (unionMin H K).card ≤ M := by
  obtain ⟨G,m,g,h⟩ := reduce r tmin ht top
  exact h.trans (graph G m g)

end Screening.Split
