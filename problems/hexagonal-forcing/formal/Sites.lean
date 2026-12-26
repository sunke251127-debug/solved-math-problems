import Facing
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {b : D.Block} {c : Bool} {i j : D.Area} {v : V}

noncomputable def sites (i : D.Area) := (verts i.val).image D.lab
noncomputable def middles (i : D.Area) := D.sites i \ D.tops
noncomputable def ports (c : Bool) (i : D.Area) := D.sites i ∩ D.starts c
noncomputable def hubs := univ.filter (fun i => (D.figures i).q=4 ∧ (D.figures i).D=0)
theorem atHub : i ∈ D.hubs ↔ (D.figures i).q=4 ∧ (D.figures i).D=0 := by simp [hubs]
theorem atSite : b ∈ D.sites i ↔ ∃ v ∈ verts i.val, D.lab v=b := mem_image
theorem atMiddle : b ∈ D.middles i ↔ b ∈ D.sites i ∧ b ∉ D.tops := mem_sdiff
theorem atPort : b ∈ D.ports c i ↔ b ∈ D.sites i ∧ b ∈ D.starts c := mem_inter
theorem site_sub (i : D.Area) : verts i.val ⊆ D.U := verts_mono (D.area_sub i)
theorem atVertex (h : v ∈ verts i.val) : D.lab v ∈ D.sites i := mem_image_of_mem _ h
theorem port_sub (c) (i) : D.ports c i ⊆ D.starts c := inter_subset_right
theorem near (i : D.Area) (t : D.Gate) :
    t.val ∈ D.sites i ↔ t ∈ D.split.neighbors i := by
  rw [D.atSite,D.split.at_i]
  change _ ↔ 0 < segs i.val (D.room t.val)
  constructor
  · rintro ⟨v,h,e⟩
    exact unequal_to_near (D.diff i t) h
      (by rw [D.end_verts (D.gate t)];exact D.labelled.mpr ⟨D.site_sub i h,e⟩)
  · intro h
    obtain ⟨p,a,q,w,g⟩ := (adjacent_segs (D.diff i t)).mp h
    obtain ⟨v,l,r⟩ := g.common
    exact ⟨v,mem_verts.mpr ⟨p,a,l⟩,(D.labelled.mp (D.room_verts _ (mem_verts.mpr ⟨q,w,r⟩))).2⟩

theorem ports_pair (i : D.Area) (c : Bool) :
    D.ports c i ∪ D.ports (!c) i = (D.split.neighbors i).image Subtype.val := by
  rw [ports,ports,← inter_union_distrib_left,D.both]
  ext b
  rw [mem_inter,mem_image]
  constructor
  · rintro ⟨h,m⟩
    exact ⟨⟨b,m⟩,(D.near i ⟨b,m⟩).mp h,rfl⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨(D.near i t).mpr h,t.property⟩

theorem ports_count (h : D.Separated) (i : D.Area) (c : Bool) :
    (D.figures i).q=(D.ports c i).card+(D.ports (!c) i).card := by
  have dis := (D.sep_view h c).mono (D.port_sub c i) (D.port_sub _ i)
  rw [← card_union_of_disjoint dis,D.ports_pair,card_image_of_injective _ Subtype.val_injective]
  rfl

theorem site_split (c : Bool) (a : b ∈ D.sites i) :
    b ∈ D.middles i ∨ b ∈ D.ports c i ∨ b ∈ D.ports (!c) i := by
  by_cases t : b ∈ D.tops
  · rw [← D.both c,mem_union] at t
    exact .inr (t.imp (fun g => D.atPort.mpr ⟨a,g⟩) fun g => D.atPort.mpr ⟨a,g⟩)
  exact .inl (D.atMiddle.mpr ⟨a,t⟩)



theorem outside {p} (m : p ∈ D.A) (a : v ∈ corners p) (h : D.lab v ∉ D.tops) :
    p ∈ D.rest := by
  apply mem_sdiff.mpr
  refine ⟨m,fun t => ?_⟩
  obtain ⟨x,n⟩ := D.terminals.at_all.mp t
  have y := (D.labelled.mp ((D.inRoom.mp n).2 a)).2
  exact h (y.symm ▸ x.property)

theorem has_area (m : v ∈ D.U) (h : D.lab v ∉ D.tops) :
    ∃ i : D.Area, v ∈ verts i.val := by
  obtain ⟨p,a,z⟩ := mem_verts.mp m
  obtain ⟨i,b⟩ := zone_here (D.outside a z h)
  exact ⟨i,mem_verts.mpr ⟨p,b,z⟩⟩

theorem site_edge {e} (m : e ∈ D.E) (a : net.hit v e) (h : D.lab v ∉ D.tops)
    (b : v ∈ verts i.val) : e ∈ edges i.val := by
  obtain ⟨p,t,g⟩ := mem_edges.mp m
  have y := hit_cell g a
  obtain ⟨j,w⟩ := zone_here (D.outside t y h)
  have z : i=j := D.split.C.unique (x:=i) (y:=j) b (mem_verts.mpr ⟨p,w,y⟩)
  exact mem_edges.mpr ⟨p,z.symm ▸ w,g⟩

theorem middle_sub (h : b ∈ D.middles i) : b.val ⊆ verts i.val := by
  obtain ⟨a,n⟩ := D.atMiddle.mp h
  obtain ⟨v,m,t⟩ := D.atSite.mp a
  have l : v ∈ b.val := D.labelled.mpr ⟨D.site_sub _ m,t⟩
  have step (e) (s : e ∈ D.inside b) : net.left e ∈ verts i.val ↔ net.right e ∈ verts i.val := by
    obtain ⟨w,y,z⟩ := D.inInside.mp s
    exact ⟨fun g => (edges_ends (D.site_edge w (.inl rfl) (y.symm ▸ n) g)).2,
        fun g => (edges_ends (D.site_edge w (.inr rfl) (z.symm ▸ n) g)).1⟩
  exact fun _ u => (D.good b).conn (fun w => w ∈ verts i.val) step v l m _ u

theorem middle_cover (n : b ∉ D.tops) : ∃ i, b ∈ D.middles i := by
  obtain ⟨i,m⟩ := D.has_area (D.rep_active b) (by rwa [rep_lab])
  exact ⟨i,D.atMiddle.mpr ⟨D.atSite.mpr ⟨_,m,D.rep_lab _⟩,n⟩⟩
end Hex.Honey.World
