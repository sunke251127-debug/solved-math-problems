import BillSet
/-! A pin charged to a region with no double contact can be sent to a
single touching cell. We first prove existence. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

noncomputable def openCells (i : D.Area) (c : Bool) :=
  i.val.filter fun u => ∃ t ∈ (D.sector i).tags u, t.val ∈ D.starts c

theorem atOpen {u} : u ∈ D.openCells i c ↔
    u ∈ i.val ∧ ∃ t ∈ (D.sector i).tags u, t.val ∈ D.starts c := mem_filter

theorem open_total (a : D.Separated) (i) (y : (D.figures i).y=0) :
    (D.openCells i true).card+(D.openCells i false).card=(D.figures i).x := by
  let Q := D.sector i
  have d : Disjoint (D.openCells i true) (D.openCells i false) := by
    apply disjoint_left.mpr
    intro u m n
    obtain ⟨h,t,b,r⟩ := D.atOpen.mp m
    obtain ⟨_,v,e,s⟩ := D.atOpen.mp n
    have z : v=t := card_le_one.mp (Q.none_double y h) _ e _ b
    exact D.not_both a r (z ▸ s)
  have u : D.openCells i true ∪ D.openCells i false=Q.layer 1 := by
    ext w
    rw [mem_union,D.atOpen,D.atOpen,Q.at_layer]
    constructor
    · rintro (⟨m,t,n,_⟩|⟨m,t,n,_⟩)
      all_goals exact ⟨m,le_antisymm (Q.none_double y m) (card_pos.mpr ⟨t,n⟩)⟩
    rintro ⟨m,n⟩
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < (Q.tags w).card by omega)
    have e := mem_union.mp ((Finset.ext_iff.mp (D.both true) t.val).mpr t.property)
    exact e.imp (fun p => ⟨m,t,h,p⟩) fun p => ⟨m,t,h,p⟩
  rw [← card_union_of_disjoint d,u]
  rfl

variable {p : D.Area → Bool} {r : D.Area → ℕ}
def Pays (p : D.Area → Bool) (i : D.Area) (b : D.Block) (u : Pt) :=
  ∃ t ∈ (D.sector i).tags u, t.val ∈ D.starts (p i) ∧
    ((b=t.val ∧ D.layerBit p t.val=p i) ∨
      (D.layerBit p t.val ≠ p i ∧ b ∈ D.middles i ∧
        ∃ j, D.lab (corner u j)=b ∧ tint j=(!(p i))))

theorem pay_cell (h : b ∈ D.billSet p r i) (y : (D.figures i).y=0) :
    ∃ u ∈ D.openCells i (p i), D.Pays p i b u := by
  have e (u) (m : u ∈ i.val) (v : D.Pays p i b u) : u ∈ D.openCells i (p i) := by
    obtain ⟨t,z,f,_⟩ := v
    exact D.atOpen.mpr ⟨m,t,z,f⟩
  rcases D.bill_split h y with z | ⟨z,g,_⟩
  · have n : b ∉ D.starts (p i) := fun t => (D.atMiddle.mp z).2 (D.inTops.mpr (D.in_gate t))
    obtain ⟨d,m,w,k⟩ := D.last_step n
    have v : D.origin (p i) d ≠ D.origin (!(p i)) d := by rwa [w]
    have l : D.Alone i (D.origin (!(p i)) d) := by rw [w]; exact D.middle_unique z
    obtain ⟨u,o,f⟩ := D.crossing_cell m v l
    have a := D.direct (p i) m
    rw [w] at a
    have bad : D.layerBit p (D.origin (p i) d) ≠ p i := fun q =>
      k ((D.pin_as (D.layer_mid p z)).mp (D.bill_member h).2 _ q a)
    have member : D.origin (p i) d ∈ D.sites i :=
      D.atVertex (mem_verts.mpr ⟨u,o,hit_cell f (end_hit ..)⟩)
    have good : D.origin (p i) d ∈ D.starts (p i) := by
      rcases D.site_split (p i) member with mid|pos|neg
      · exact (bad (D.layer_mid p mid)).elim
      · exact (D.atPort.mp pos).2
      · exact (k (mem_minima.mp (D.atPort.mp neg).2 _ (D.via_view.mpr a)).symm).elim
    let t : D.Gate := ⟨_,D.inTops.mpr (D.in_gate good)⟩
    obtain ⟨j,hj⟩ := mem_corners.mp (hit_cell f (end_hit (p i) d))
    obtain ⟨s,hs⟩ := mem_corners.mp (hit_cell f (end_hit (!(p i)) d))
    have pe : D.Pays p i b u := by
      refine ⟨t,D.tag_of_corner o j t (congrArg D.lab hj),good,
        .inr ⟨bad,z,s,(congrArg D.lab hs).trans w,?_⟩⟩
      rw [← corner_tint u,hs]
      cases p i <;> rfl
    exact ⟨u,e _ o pe,pe⟩
  · obtain ⟨m,u⟩ := D.atPort.mp z
    let t : D.Gate := ⟨b,D.inTops.mpr (D.in_gate u)⟩
    have a : t ∈ (D.sector i).near := (D.near i t).mp m
    obtain ⟨q,l,k⟩ := (D.sector i).chosen a
    have pe : D.Pays p i b q := ⟨t,k,u,.inl ⟨rfl,g⟩⟩
    exact ⟨q,e _ l pe,pe⟩

end Hex.Honey.World
