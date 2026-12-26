import Long

/-! Surrounded cells and the graph on internal vertices. A finite set of
centres with all six neighbours in A uses strictly more than twice that
number of interior vertices of A, if the set is nonempty. -/
namespace Hex.Honey
open Finset
variable {A S : Finset Pt} {p : Pt}

def Wrapped (A : Finset Pt) (p : Pt) : Prop := ∀ i : I, p+dir i ∈ A
instance (A : Finset Pt) (p : Pt) : Decidable (Wrapped A p) := by unfold Wrapped; infer_instance

def enclosed (A S : Finset Pt) := S.filter (Wrapped A)

theorem in_enclosed : p ∈ enclosed A S ↔ p ∈ S ∧ Wrapped A p := mem_filter
theorem enclosed_sub (A S : Finset Pt) : enclosed A S ⊆ S := filter_subset ..
theorem enclosed_sum (A S : Finset Pt) :
    (enclosed A S).card=∑ p ∈ S, if Wrapped A p then 1 else 0 := count_sum ..
theorem Wrapped.side (w : Wrapped A p) {q} (a : Adj p q) : q ∈ A := by
  obtain ⟨i,rfl⟩ := a
  exact w i
theorem Wrapped.at_corner (w : Wrapped A p) (m : p ∈ A) (i) :
    corner p i ∈ buried A := in_buried.mpr ((star_full m i).mpr ⟨w _,w _⟩)

theorem edge_cell (m : A.Nonempty) : ∃ p ∈ A, p+dir 0 ∉ A := by
  obtain ⟨p,b,h⟩ := exists_max_image A Prod.fst m
  refine ⟨p,b,fun x => ?_⟩
  have y : p.1+1 ≤ p.1 := h _ x
  omega

theorem enclosed_not_all (m : A.Nonempty) : (enclosed A A).card < A.card := by
  obtain ⟨p,a,n⟩ := edge_cell m
  exact card_lt_card ⟨enclosed_sub ..,fun s => n ((in_enclosed.mp (s a)).2 0)⟩

theorem buried_sum (A : Finset Pt) :
    ∑ p ∈ A, (corners p ∩ buried A).card=3*(buried A).card := by
  rw [← star_sum,sum_congr rfl (g:=fun _ => 3)
    (fun _ m => in_buried.mp m),sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem enclosed_strict (m : (enclosed A A).Nonempty) :
    2*(enclosed A A).card < (buried A).card := by
  have h (p) (a : p ∈ A) :
      6*(if Wrapped A p then 1 else 0) ≤ (corners p ∩ buried A).card := by
    split
    next w =>
      have u : corners p ⊆ buried A := by
        intro v hv
        obtain ⟨i,rfl⟩ := mem_corners.mp hv
        exact w.at_corner a i
      rw [inter_eq_left.mpr u,corners_card]
    next => simp
  obtain ⟨p,x,y⟩ := edge_cell m
  obtain ⟨a,w⟩ := in_enclosed.mp x
  have b := w 0
  have u : ¬ Wrapped A (p+dir 0) := fun z => y (in_enclosed.mpr ⟨b,z⟩)
  have z : 6*(if Wrapped A (p+dir 0) then 1 else 0) <
      (corners (p+dir 0) ∩ buried A).card := by
    rw [if_neg u,mul_zero,card_pos]
    exact ⟨corner p 0,mem_inter.mpr ⟨by rw [← corner_swap p 0];exact has_corner ..,
      w.at_corner a 0⟩⟩
  have l := sum_lt_sum h ⟨_,b,z⟩
  rw [← mul_sum,← enclosed_sum,buried_sum] at l
  omega

theorem enclosed_le (A : Finset Pt) :
    2*(enclosed A A).card ≤ (buried A).card := by
  by_cases m : (enclosed A A).Nonempty
  · exact (enclosed_strict m).le
  simp [not_nonempty_iff_eq_empty.mp m]

set_option maxHeartbeats 6000000 in
theorem opposite_capacity (m : Mask) (c : Bool)
    (ok : ∀ i, freeAt m i=true → tint i=c) :
    3+six (fullAt m (!c)) ≤ six m := by
  revert c
  refine cases6 (P:=fun s => ∀ c, (∀ i, freeAt s i=true → tint i=c) →
    3+six (fullAt s (!c)) ≤ six s) ?_ m
  decide +kernel
end Hex.Honey
