import SplitHighMarks

/-! Project a transversal onto the pair support. A missed pair costs all
of its marks and saves at most one point of the projected cover. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane Screening.Split.Ordering Screening.Split.Recovery
variable {α : Type} [LinearOrder α] {T S e f X : Finset α} {a b x y : α}
variable {H G A E : Fam α} {I : Finset α → Finset α} {z : Finset α → α}
variable {t s c K : ℕ} {m : Finset α → ℕ}


def missed (E : Fam α) (T : Finset α) :=
  E.filter (fun e => Disjoint e T)

theorem absent_cost (p : Marked A z I K) (h : Meets A T) :
    ∑ i ∈ missed (A.image I) T, Screening.Hits.mass A I i ≤ (T \ supp (A.image I)).card := by
  have sub : (missed (A.image I) T).biUnion (fibre A z I) ⊆ T \ supp (A.image I) := by
    intro x xm
    obtain ⟨i,u,r⟩ := mem_biUnion.mp xm
    have d := (mem_filter.mp u).2
    obtain ⟨e,ep,rfl⟩ := mem_image.mp r
    obtain ⟨m,n⟩ := mem_filter.mp ep
    obtain ⟨y,ye,yt⟩ := h e m
    have eq : y=z e := by
      by_contra g
      exact disjoint_left.mp d (n ▸ (Cut.outer p e m y ye g)) yt
    exact mem_sdiff.mpr ⟨eq ▸ yt,(Cut.point p e m).2⟩
  have sep : (missed (A.image I) T : Set (Finset α)).PairwiseDisjoint (fibre A z I) :=
    fun _ _ _ _ n => fibre_disjoint p n
  have y := card_le_card sub
  rw [card_biUnion sep,sum_congr rfl (fun i _ => fibre_size p i)] at y
  exact y

theorem make_cover (p : Marked A z I K) (h : Meets A T) (ht : 3 ≤ T.card) :
    ∃ R : Finset α, Meets (A.image I) R ∧
      R.card ≤ (T ∩ supp (A.image I)).card + (missed (A.image I) T).card ∧ R.card ≤ T.card := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < T.card by omega)
  haveI : Nonempty α := ⟨x⟩
  let E := A.image I
  let S := missed E T
  have member : ∀ i ∈ S, ∃ v ∈ i, True := by
    intro i m
    have z := ((Cut.cover p) _ (mem_filter.mp m).1).1
    obtain ⟨x,xs⟩ := card_pos.mp (show 0 < i.card by omega)
    exact ⟨x,xs,trivial⟩
  choose! f fm _ using member
  let R := (T ∩ supp E) ∪ S.image f
  have r : R.card ≤ (T ∩ supp E).card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  refine ⟨R,?_,r,?_⟩
  · intro i m
    by_cases q : Disjoint i T
    · have z : i ∈ S := mem_filter.mpr ⟨m,q⟩
      exact ⟨f i,fm _ z,mem_union_right _ (mem_image_of_mem f z)⟩
    obtain ⟨v,vi,vt⟩ := not_disjoint_iff.mp q
    exact ⟨v,vi,mem_union_left _ (mem_inter.mpr ⟨vt,in_supp m vi⟩)⟩
  · have z : (∑ _ ∈ S, 1) ≤ (T \ supp E).card :=
      (sum_le_sum (fun _ u => mass_pos (mem_filter.mp u).1)).trans (absent_cost p h)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at z
    have w := card_sdiff_add_card_inter T (supp E)
    omega

theorem as_graph (p : Marked A z I (T.card+s)) (h : Meets A T)
    (ht : 3 ≤ T.card) (cap : ∀ e ∈ A.image I, Screening.Hits.mass A I e ≤ s+1) :
    ∃ R, Bounded (A.image I) R (Screening.Hits.mass A I) T.card (s+1) := by
  obtain ⟨R,r,_,sm⟩ := make_cover p h ht
  refine ⟨R,⟨?_,fun _ m => mass_pos m,?_⟩,sm,cap⟩
  · intro e m
    obtain ⟨x,xe,xr⟩ := r _ m
    exact ⟨((Cut.cover p) _ m).1, x,xr,xe⟩
  · intro e m
    obtain ⟨W,cost,_,dis,j⟩ := Cut.compress p m
    refine ⟨W,by omega,dis,?_⟩
    intro f fm
    obtain ⟨n,k⟩ := mem_erase.mp fm
    obtain ⟨x,xm,xf⟩ := j _ k n
    exact ⟨x,xf,xm⟩

theorem restored (p : Marked A z I K) (h : Meets A T)
    (ht : 3 ≤ T.card) (hc : 2 ≤ c)
    (f : Full (A.image I) (Screening.Hits.mass A I) T.card c) :
    T ⊆ supp (A.image I) ∧ Meets (A.image I) T := by
  obtain ⟨R,u,l,_⟩ := make_cover p h ht
  have lo := (full_cover f u).trans ((card_le_card inter_subset_left).trans l)
  have ub : (∑ _ ∈ missed (A.image I) T, 2) ≤ (T \ supp (A.image I)).card := by
    refine (sum_le_sum ?_).trans (absent_cost p h)
    intro i m
    exact hc.trans (f.weights _ (mem_filter.mp m).1).ge
  rw [sum_const,Nat.nsmul_eq_mul] at ub
  have v := card_sdiff_add_card_inter T (supp (A.image I))
  have z : missed (A.image I) T=∅ := card_eq_zero.mp (by omega)
  refine ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)),?_⟩
  intro e em
  apply not_disjoint_iff.mp
  intro d
  have w : e ∈ missed (A.image I) T := mem_filter.mpr ⟨em,d⟩
  simp [z] at w

end Screening.Split.High
