import WheelBase

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {p q : Pt}

theorem wrapped_end (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+(Honey.enclosed D.A D.A).card)
    (t : D.Gate) (m : p ∈ D.room t.val) (w : Wrapped D.A p) : Wrapped (D.room t.val) p := by
  have other (q) (n : q ∈ D.A) (a : Adj p q) (v : q ∉ D.room t.val) : q ∈ D.rest := by
    rw [← D.full] at n
    refine (mem_union.mp n).resolve_right (fun u => ?_)
    obtain ⟨b,h⟩ := D.terminals.at_all.mp u
    have e := D.terminals.unique_adj (x:=t) m h a
    subst b
    exact v h
  intro j
  by_contra n
  have a : Adj p (p+dir j) := ⟨j,rfl⟩
  obtain ⟨i,h⟩ := zone_here (other _ (w j) a n)
  have y := D.outer_region hk l z i
  have one : lengthT i.val (D.room t.val) ≤ 1 := (D.sector i).all_short y.2.2 t
  have two : 2 ≤ (D.figures i).q := by
    have := y.2.1
    unfold Region.listed at this
    omega
  have b : degreeA (D.room t.val) (p+dir j)=2 :=
    (D.sector i).sides_exact y.2.2 two h
      ((D.sector i).tag.mpr (degree_pos.mpr ⟨p,m,a.symm⟩))
  have step (d) (e : Adj (p+dir j) (p+dir d)) : p+dir d ∈ D.room t.val := by
    by_contra f
    obtain ⟨u,g⟩ := zone_here (other _ (w d) ⟨d,rfl⟩ f)
    have ie : i=u := (regions D.rest).unique_adj h g e
    subst u
    exact e.ne (card_le_one.mp one _ (in_contact.mpr ⟨h,p,m,a.symm⟩) _
      (in_contact.mpr ⟨g,p,m,(show Adj p (p+dir d) from ⟨d,rfl⟩).symm⟩))
  have s : nbr (p+dir j) ∩ wheel p ⊆ nbr (p+dir j) ∩ D.room t.val := by
    intro u v
    obtain ⟨f,d⟩ := mem_inter.mp v
    refine mem_inter.mpr ⟨f,?_⟩
    rcases mem_insert.mp d with rfl|o
    · exact m
    obtain ⟨r,rfl⟩ := mem_nbr.mp o
    exact step _ (mem_nbr.mp f)
  have c := wheel_degree a
  rw [degree_nbr] at c b
  have := card_le_card s
  omega

theorem outer_wheel (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+(Honey.enclosed D.A D.A).card)
    (t : D.Gate) (m : p ∈ D.room t.val) (w : Wrapped D.A p) :
    D.room t.val=wheel p ∧ D.innerEnd t=1 ∧ D.numRegion t=3 := by
  let A := D.room t.val
  let c := D.hue t.val
  have f : Flat A := D.end_flat (D.gate t)
  have b : Balanced A := D.end_balanced (D.gate t)
  have d : Disjoint A D.rest := D.room_sep.symm.mono_left (D.terminals.suball t)
  have g : Guard A D.rest c := D.guarded (D.gate t) D.rest_sub d
  have s : Honey.enclosed D.A A ⊆ Honey.enclosed A A := by
    intro r h
    obtain ⟨u,v⟩ := in_enclosed.mp h
    exact in_enclosed.mpr ⟨u,D.wrapped_end hk l z t u v⟩
  have e : (Honey.enclosed D.A A).Nonempty := ⟨p,in_enclosed.mpr ⟨m,w⟩⟩
  have v : 2*D.innerEnd t+4 ≤ (buried A).card ∧
      ((buried A).card ≤ 2*D.innerEnd t+4 → D.innerEnd t=1) := buried_fringe s e
  have h := (b.counts f c).2.2.1
  have r := (b.counts f c).2.2.2.2
  have y := g.split
  have u : along A D.rest=D.numContact t+D.numRegion t := D.uses t
  have x : A.card=2*D.numRegion t+D.innerEnd t ∧ D.numContact t=D.numRegion t :=
    D.outer_end hk l z t
  have one : D.innerEnd t=1 := v.2 (by omega)
  have no : missed A D.rest c=∅ := card_eq_zero.mp (by omega)
  have low (q) (a : q ∈ A) : 2 ≤ degreeA A q := by
    have := g.each d a
    rw [no,inter_empty,card_empty] at this
    omega
  have edge : spanE A=A.card+5 := by have := b.span f c;omega
  have eq : A=wheel p := wheel_only m (D.wrapped_end hk l z t m w) f.linked low edge
  have seven : A.card=7 := by rw [eq,wheel_size]
  exact ⟨eq,one,by omega⟩

theorem outer_centres (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+(Honey.enclosed D.A D.A).card)
    (m : p ∈ D.A) (w : Wrapped D.A p) :
    ∃ t : D.Gate, D.room t.val=wheel p ∧ D.innerEnd t=1 ∧ D.numRegion t=3 := by
  rw [← D.full] at m
  rcases mem_union.mp m with a|a
  · obtain ⟨i,u⟩ := zone_here a
    have s : 0 < D.innerArea i := card_pos.mpr ⟨_,D.in_dark u w⟩
    exact (Nat.ne_of_gt s (D.outer_region hk l z i).1).elim
  obtain ⟨t,u⟩ := D.terminals.at_all.mp a
  exact ⟨t,D.outer_wheel hk l z t u w⟩

end Hex.Honey.World
