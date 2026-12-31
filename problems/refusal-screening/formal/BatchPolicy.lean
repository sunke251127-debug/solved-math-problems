import BatchCore
namespace Screening.BatchTwo
open Finset
variable {G : Fam} {n d b : ℕ} {P X U : F}

/-- If the residual purchases handle any single failure outside the
advance purchases, then the stated complete-information budget suffices. -/
theorem policy (r : Rank G n) (g : Safe G) (a : Select G P X)
    (hb : n ≤ b) (step : ∀ x ∈ X, ∃ W : F,
      W.card ≤ b ∧ Select (rest G P x) (U ∪ W) U) :
    Two G (P.card+U.card+b) := by
  let I := P ∪ U
  have cI : I.card ≤ P.card+U.card := card_union_le _ _
  refine ⟨I,fun R sub size => ?_⟩
  by_cases pair : 2 ≤ R.card
  · obtain ⟨C,h,dj⟩ := g R size
    have c := r C h
    have z := card_union_le I C
    refine ⟨I ∪ C,subset_union_left,by omega,fun D dv eq => ?_⟩
    have f : R ⊆ D := eq ▸ inter_subset_left
    have u := eq_of_subset_of_card_le f (by omega)
    exact ⟨C,h,subset_union_right,u ▸ dj⟩
  by_cases p : R = ∅
  · obtain ⟨C,h,u⟩ := a.existsC
    have l : C ⊆ I := Subset.trans u subset_union_left
    refine ⟨I,by rfl,by omega,fun D _ eq => ⟨C,h,l,disjoint_left.mpr ?_⟩⟩
    intro y yC yD
    have t : y ∈ D ∩ I := mem_inter.mpr ⟨yD,l yC⟩
    rw [eq,p] at t
    exact notMem_empty _ t
  obtain ⟨x,xe⟩ := (card_eq_one (s:=R)).mp (by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr p)
    omega)
  subst R
  have sees : ∀ D : F, D ∩ I = {x} → ∀ y ∈ D, y ∈ I → y = x := by
    intro D eq y ym yl
    have t : y ∈ D ∩ I := mem_inter.mpr ⟨ym,yl⟩
    rw [eq] at t
    exact mem_singleton.mp t
  by_cases hx : x ∈ X
  · obtain ⟨W,w,s⟩ := step x hx
    have v := card_union_le I W
    refine ⟨I ∪ W,subset_union_left,by omega,fun D dv eq => ?_⟩
    have xd : x ∈ D := (mem_inter.mp (show x ∈ D ∩ I by simp [eq])).1
    have off : ∃ T, rest G P x T ∧ T ⊆ U ∪ W ∧ Disjoint T D := by
      by_cases all : ∀ y ∈ D, y = x
      · obtain ⟨T,ht,tb⟩ := s.existsC
        refine ⟨T,ht,tb,disjoint_left.mpr ?_⟩
        obtain ⟨C,_,cx,rfl⟩ := ht
        intro y yw yd
        exact cx (all y yd ▸ (mem_sdiff.mp yw).1)
      push Not at all
      obtain ⟨y,yd,ne⟩ := all
      obtain ⟨T,ht,tb,yn⟩ := s.miss y fun m => ne (sees D eq y yd (mem_union_right _ m))
      refine ⟨T,ht,tb,disjoint_left.mpr ?_⟩
      obtain ⟨C,_,cx,rfl⟩ := ht
      have small : (D.erase x).card ≤ 1 := by
        rw [card_erase_of_mem xd]
        omega
      intro z zm zd
      have t : z ≠ x := fun zx => cx (zx ▸ (mem_sdiff.mp zm).1)
      have same := card_le_one.mp small z (mem_erase.mpr ⟨t,zd⟩) y (mem_erase.mpr ⟨ne,yd⟩)
      exact yn (same ▸ zm)
    obtain ⟨_,⟨C,h,cn,rfl⟩,cw,dd⟩ := off
    refine ⟨C,h,?_,disjoint_left.mpr ?_⟩
    · intro y yc
      by_cases yp : y ∈ P
      · exact mem_union_left _ (mem_union_left _ yp)
      rcases mem_union.mp (cw (mem_sdiff.mpr ⟨yc,yp⟩)) with yu|yw
      · exact mem_union_left _ (mem_union_right _ yu)
      exact mem_union_right _ yw
    intro y yc yd
    by_cases yp : y ∈ P
    · exact cn (sees D eq y yd (mem_union_left _ yp) ▸ yc)
    exact disjoint_left.mp dd (mem_sdiff.mpr ⟨yc,yp⟩) yd
  obtain ⟨C,h,u,v⟩ := a.miss x hx
  have l : C ⊆ I := Subset.trans u subset_union_left
  refine ⟨I,by rfl,by omega,fun D _ eq => ⟨C,h,l,disjoint_left.mpr ?_⟩⟩
  intro y yc yd
  exact v (sees D eq y yd (l yc) ▸ yc)
end Screening.BatchTwo
