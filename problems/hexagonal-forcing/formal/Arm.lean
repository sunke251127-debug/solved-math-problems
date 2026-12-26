import Sites
import HubGeometry
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {w : D.Area} {p : Pt} {g : I}

theorem tag_of_corner (h : p ∈ w.val) (i : I) (t : D.Gate)
    (e : D.lab (corner p i)=t.val) : t ∈ (D.sector w).tags p := by
  apply (D.sector w).tag.mpr
  apply hit_adj (disjoint_left.mp (D.diff w t) h) i
  rw [D.end_verts (D.gate t)]
  exact D.labelled.mpr ⟨has_vertex (D.area_sub w h) i,e⟩

theorem at_flag (h : p ∈ w.val) (t : D.Gate) (i : I) :
    D.lab (corner p i)=t.val ↔ flag (ringBits (D.room t.val) p) i=true := by
  rw [← hit_corner (disjoint_left.mp (D.diff w t) h),D.end_verts (D.gate t),
    D.labelled,and_iff_right (has_vertex (D.area_sub w h) i)]

structure Arm (D : World) (w : D.Area) (p : Pt) (g : I) where
  f : (D.sector w).Frame p g
  a : D.Gate
  b : D.Gate
  l : a ∈ (D.sector w).tags (leafL p g)
  r : b ∈ (D.sector w).tags (leafR p g)
  ne : a ≠ b

theorem arm (u : w ∈ D.hubs) (c : Bool) :
    ∃ p g, Nonempty (D.Arm w p g) ∧ low g=c := by
  obtain ⟨h,k⟩ := D.atHub.mp u
  obtain ⟨p,g,f,r⟩ := Sector.frame (Q:=D.sector w) h k c
  obtain ⟨a,b,y,z,n⟩ := f.pair
  exact ⟨p,g,⟨⟨f,a,b,y,z,n⟩⟩,r⟩

namespace Arm
variable {D}
variable (L : D.Arm w p g)
include L

theorem opposite : Nonempty (D.Arm w p (g+3)) := by
  obtain ⟨a,b,y,z,n⟩ := L.f.other.pair
  exact ⟨⟨L.f.other,a,b,y,z,n⟩⟩

theorem live : p ∈ D.A := D.area_sub w L.f.here
theorem liveL : leafL p g ∈ D.A := D.area_sub w L.f.left
theorem liveR : leafR p g ∈ D.A := D.area_sub w L.f.right

theorem center_mid (i : I) : D.lab (corner p i) ∈ D.middles w := by
  refine D.atMiddle.mpr ⟨D.atVertex (has_vertex L.f.here i),fun n => ?_⟩
  exact L.f.none ⟨_,n⟩ (D.tag_of_corner L.f.here i ⟨_,n⟩ rfl)

theorem left_mark :
    D.lab (corner (leafL p g) g)=L.a.val ∧
    D.lab (corner (leafL p g) (g+1))=L.a.val ∧
    D.lab (corner (leafL p g) (g+5))=L.a.val ∧
    D.lab (extra p g) ≠ L.a.val := by
  have u : Fold (ringBits (D.room L.a.val) (leafL p g)) g := L.f.left_fold L.l
  obtain ⟨a,b,n,_,_,e⟩ := fold_flags u
  have t := D.at_flag (w:=w) (p:=leafL p g) L.f.left L.a
  exact ⟨(t _).mpr a,(t _).mpr b,(t _).mpr e,
    fun h => Bool.false_ne_true (n.symm.trans ((t _).mp h))⟩

theorem right_mark :
    D.lab (corner (leafR p g) (g+1))=L.b.val ∧
    D.lab (corner (leafR p g) (g+2))=L.b.val ∧
    D.lab (corner (leafR p g) (g+3))=L.b.val ∧
    D.lab (extra p g) ≠ L.b.val := by
  have u : Fold (ringBits (D.room L.b.val) (leafR p g)) (g+2) := L.f.right_fold L.r
  obtain ⟨a,b,_,_,n,e⟩ := fold_flags u
  rw [step23] at b
  rw [step20] at n
  rw [step21] at e
  have t := D.at_flag (w:=w) (p:=leafR p g) L.f.right L.b
  exact ⟨(t _).mpr e,(t _).mpr a,(t _).mpr b,fun h => Bool.false_ne_true
    (n.symm.trans ((t _).mp (by rwa [extra_r])))⟩

theorem left_port (s : D.Separated) : L.a.val ∈ D.ports (low g) w :=
  D.atPort.mpr ⟨(D.near w L.a).mpr ((D.sector w).incident L.f.left L.l),
    (D.side_eq s (D.gate L.a)).mpr (L.f.left_hue L.l)⟩

theorem right_port (s : D.Separated) : L.b.val ∈ D.ports (low g) w :=
  D.atPort.mpr ⟨(D.near w L.b).mpr ((D.sector w).incident L.f.right L.r),
    (D.side_eq s (D.gate L.b)).mpr (L.f.right_hue L.r)⟩

theorem at_least (s : D.Separated) : 2 ≤ (D.ports (low g) w).card := by
  have h : ({L.a.val,L.b.val} : Finset D.Block) ⊆ D.ports (low g) w :=
    insert_subset (L.left_port s) (singleton_subset_iff.mpr (L.right_port s))
  have n : L.a.val ≠ L.b.val := fun k => L.ne (Subtype.ext k)
  simpa [n] using card_le_card h

theorem exactly (s : D.Separated) : (D.ports (low g) w).card=2 := by
  obtain ⟨R⟩ := L.opposite
  have a := L.at_least s
  have b := R.at_least s
  rw [low_opp] at b
  have k := D.ports_count s w (low g)
  have h : (D.figures w).q=4 := L.f.four
  omega

theorem all_ports (s : D.Separated) {y} (m : y ∈ D.ports (low g) w) :
    y=L.a.val ∨ y=L.b.val := by
  have h : ({L.a.val,L.b.val} : Finset D.Block) ⊆ D.ports (low g) w :=
    insert_subset (L.left_port s) (singleton_subset_iff.mpr (L.right_port s))
  have n : L.a.val ≠ L.b.val := fun k => L.ne (Subtype.ext k)
  have eq := eq_of_subset_of_card_le h (by simp [L.exactly s,n])
  rwa [← eq,mem_insert,mem_singleton] at m
end Arm
end Hex.Honey.World
