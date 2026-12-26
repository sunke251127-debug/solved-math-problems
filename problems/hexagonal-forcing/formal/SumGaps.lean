import WeightCap

/-! Arithmetic of saturated graphs with minimum outer layer. The
stronger statements hold for the minimum total area as a special case. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

theorem centre_sum (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    (∑ t, D.capSum t)=D.centres ∧ (∑ t, D.innerEnd t)=D.centres := by
  have a := (D.outer_price hk l z).1
  have b := (D.centre_charge hk l z).1
  have se : (∑ t, D.innerEnd t) ≤ D.centres := by
    let U := fun t : D.Gate => Honey.enclosed D.A (D.room t.val)
    have h : (univ.biUnion U).card=∑ t, D.innerEnd t :=
      card_biUnion fun i _ j _ n =>
        (apart_cells (D.terminals.sep n)).mono (enclosed_sub ..) (enclosed_sub ..)
    rw [← h]
    refine card_le_card ?_
    intro p x
    obtain ⟨t,_,m⟩ := mem_biUnion.mp x
    obtain ⟨q,w⟩ := in_enclosed.mp m
    exact in_enclosed.mpr ⟨(D.inRoom.mp q).1,w⟩
  have u := sum_le_sum (s:=univ) (fun t _ => D.inner_cap t)
  omega

theorem count_areas (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    Fintype.card D.Area=2*((k-3)/4)+1+∑ i,(D.figures i).D := by
  have a : 2 ≤ k := by omega
  letI := D.area_non a l
  have s := D.separated a l
  have m := (D.side_totals hk l z).1
  have h : 4 < Fintype.card D.Gate := by omega
  let P := D.certificate s h
  have f : 2*D.A.card+9+Fintype.card D.Area=9*Fintype.card D.Gate+
      (∑ i,(D.figures i).D)+2*(∑ t,D.capSum t) := by
    rw [← D.explicit_area s h]
    exact P.accounting
  have e := (D.centre_sum a l z).1
  have u := (main_result.2.2 k hk).2.2.2.1
  omega

noncomputable def gap (i : D.Area) : ℤ :=
  ((D.figures i).q:ℤ)+2*((D.figures i).D:ℤ)-3-D.target i

theorem gaps (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    (∑ i, D.gap i)=(((k-3)%4:ℕ):ℤ) := by
  have a : 2 ≤ k := by omega
  letI := D.area_non a l
  obtain ⟨m,x,y⟩ := D.side_totals hk l z
  have h := D.total_ends
  have g := D.count_areas hk l z
  simp only [gap,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,
    sum_const,nsmul_eq_mul,card_univ,D.target_sum (D.separated a l) x y]
  omega

end Hex.Honey.World
