import AxisHit
import PairNext
import PairLedger
import HalfForks
import HubMarks
import RayNeighbour

/-! Both exceptional central types are excluded. Only one of the seven possible residues requires a center of positive defect. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace PairAxes
variable {D} (p : D.PairAxes)

theorem hub_stop (hk : 7≤k) (a : Optimal D.A k) (b : p.half.areaMap i=i)
    (r : p.first.areaMap i=i) (z : p.second.areaMap i=i)
    (f : D.Binary) (u : i ∈ D.hubs) : False := by
  have h : 3≤k := by omega
  obtain ⟨j,⟨n,t,m,w⟩,light⟩ := p.light_neighbour hk a b r
  have d : D.numRegion t=2 := by
    have y : 1<(D.adjacentAreas t).card :=
      one_lt_card.mpr ⟨j,D.at_area.mpr w,i,D.at_area.mpr m,n⟩
    rw [← D.area_card]
    exact le_antisymm (f t) y
  obtain ⟨v,y,o⟩ := D.joint_colours h a u (!D.hue t.val)
  have off : D.hue t.val≠D.hue v.val := by rw [o]; simp
  obtain ⟨_,_,F,_,e,q,_⟩ := D.hub_form h a u m (D.at_joint.mp y).1 off
  obtain ⟨Z,g,l⟩ := D.ray_wing h a light n m w d q
  have apart : Apart (hubCells.toFinset \ (Seat.cap postA).toFinset)
      (turned postA Z).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← e,← q.2,← l]
    exact D.wing_far n w m
  obtain ⟨x,c,s⟩ := hub_stops Z g apart
  have member : F.f x ∈ D.wing i j t := by rw [l];exact mem_image_of_mem _ c
  have cell : F.f x ∈ D.A := by
    rcases mem_union.mp member with v|v
    · rcases mem_union.mp (mem_sdiff.mp v).1 with y|y
      · exact D.area_sub j y
      obtain ⟨t',_,p⟩ := (D.sector j).in_visible.mp y
      exact D.room_sub _ (mem_filter.mp p).1
    exact D.room_sub _ (mem_sdiff.mp v).1
  obtain ⟨q,v,hq,close⟩ := p.detect r z e s
  exact disjoint_left.mp (D.wing_disjoint n w m) (q.fence h a v hq f cell close) member

theorem order (hk : 3≤k) (a : Optimal D.A k) (t : D.PairAxes) : PairOrder k := by
  obtain ⟨i,b,c,d⟩ := t.fixed hk a
  rcases t.ledger hk a b c with v|⟨y,z⟩|⟨y,z⟩
  · exact v
  · have w := t.half.simple_joints hk a t.rotate.switch (by omega)
    have v := t.near_small (by omega : 7≤k) a b c w
    unfold tag at z
    split at z <;> omega
  have w := t.half.simple_joints hk a t.rotate.switch (by omega)
  have u : i ∈ D.hubs := by
    have l := D.region_list hk a.2.2.1 a.2.2.2 i
    unfold Region.listed at l
    unfold tag at z
    apply D.atHub.mpr
    split at z <;> omega
  exact (t.hub_stop (by omega : 7≤k) a b c d w u).elim

end PairAxes

theorem two_axes_order {A : Finset Pt} (hk : 3≤k) (a : Optimal A k)
    (s : TwoAxes A) : PairOrder k := by
  obtain ⟨M,m⟩ := a.2.1
  let W : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨p⟩ := PairAxes.of_axes (D:=W) s
  exact p.order hk a

end Hex.Honey.World
