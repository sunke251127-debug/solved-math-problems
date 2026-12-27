import RimModel
import Catalogue

/-! A necessary bipartite balance test for each individual clipped sector. -/
namespace Hex.Honey
open Finset

theorem Sector.visible_balanced {Y : Type} [Fintype Y] (Q : Sector Y) (h : Q.Compact) :
    Balanced Q.visible := by
  have no : buried Q.visible=∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨v,m⟩
    obtain ⟨p,g,a⟩ := mem_verts.mp (mem_filter.mp m).1
    obtain ⟨i,b,r⟩ := Q.in_visible.mp g
    have sub : star Q.visible v ⊆ Q.sight i := by
      intro q w
      obtain ⟨s,t⟩ := mem_filter.mp w
      obtain ⟨j,_,y⟩ := Q.in_visible.mp s
      have f := Q.T.unique (mem_verts.mpr ⟨p,(mem_filter.mp r).1,a⟩)
        (mem_verts.mpr ⟨q,(mem_filter.mp y).1,t⟩)
      exact f.symm ▸ y
    have l := card_le_card sub
    have d : (star Q.visible v).card=3 := in_buried.mp m
    rw [d,(Q.sight_pair h b).2] at l
    omega
  have f := halfTrio Q.visible true
  have g := halfTrio Q.visible false
  simp only [deep,no,colour,filter_empty,card_empty] at f g
  unfold Balanced
  omega

namespace World
open scoped Classical
variable (D : World) {i : D.Area} {v : V}
noncomputable abbrev clip (i : D.Area) := i.val ∪ D.eyes i

theorem eye_label (a : v ∈ verts (D.eyes i)) : D.lab v ∈ D.tops := by
  obtain ⟨p,m,g⟩ := mem_verts.mp a
  obtain ⟨t,_,b⟩ := (D.sector i).in_visible.mp m
  rw [D.room_label (t:=t) (mem_filter.mp b).1 g]
  exact t.property

theorem eye_at (a : v ∈ verts i.val) (n : D.lab v ∈ D.tops) :
    v ∈ verts (D.eyes i) := by
  let t : D.Gate := ⟨D.lab v,n⟩
  have w : v ∈ verts (D.room t.val) := by
    rw [D.end_verts (D.gate t)]
    exact D.lab_mem (D.site_sub i a)
  obtain ⟨p,m,c⟩ := mem_verts.mp a
  obtain ⟨q,b,g⟩ := mem_verts.mp w
  have u : Adj p q :=
    (share_corner c g).resolve_left (fun e => disjoint_left.mp (D.diff i t) m (e.symm ▸ b))
  have y : t ∈ (D.sector i).near :=
    (D.near ..).mp (D.atVertex (mem_verts.mpr ⟨_,m,c⟩))
  exact mem_verts.mpr ⟨q,(D.sector i).in_visible.mpr
    ⟨t,y,in_contact.mpr ⟨b,p,m,u.symm⟩⟩,g⟩

noncomputable abbrev bulk (i : D.Area) := verts i.val \ verts (D.eyes i)

theorem bulk_iff (h : v ∈ D.U) : v ∈ D.bulk i ↔ D.lab v ∈ D.middles i := by
  rw [bulk,mem_sdiff,D.atMiddle]
  exact ⟨fun ⟨a,n⟩ => ⟨D.atVertex a,fun b => n (D.eye_at a b)⟩,
    fun ⟨a,n⟩ => ⟨D.middle_sub (D.atMiddle.mpr ⟨a,n⟩) (D.lab_mem h),
      fun y => n (D.eye_label y)⟩⟩

theorem clip_balanced (h : (D.sector i).Compact) : Balanced (D.clip i) := by
  have single : ∀ v ∈ D.bulk i, net.degree D.pairs v=1 :=
    fun _ a => D.single (D.site_sub i (mem_sdiff.mp a).1)
  have mates (e) (m : e ∈ D.pairs) : net.left e ∈ D.bulk i ↔ net.right e ∈ D.bulk i := by
    have y := D.inPairs.mp m
    obtain ⟨l,r⟩ := edges_ends (D.edge_sub y)
    rw [D.bulk_iff l,D.bulk_iff r,D.matched y]
  have b := colour_eq mates single
  have f : Balanced (D.eyes i) := (D.sector i).visible_balanced h
  have e (c) : half (D.clip i) c=(colour (D.bulk i) c).card+half (D.eyes i) c := by
    have q : verts (D.clip i)=D.bulk i ∪ verts (D.eyes i) := by
      rw [clip,verts_union,bulk,sdiff_union_self_eq_union]
    unfold half colour
    rw [q,filter_union]
    exact card_union_of_disjoint (sdiff_disjoint.mono (filter_subset ..) (filter_subset ..))
  unfold Balanced at *
  rw [e,e,b,f]

end World
end Hex.Honey
