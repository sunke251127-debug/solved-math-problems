import ExactArea
import OuterNodes
import ClipBalance

/-! The entire incidence structure and the clipped tiles are
independent of the perfect matching, as sets in the given embedding. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 96000
variable (D E : World)

theorem starts_equiv (e : D.A=E.A) (c : Bool) (b : D.Block) :
    D.blockEquiv E e b ∈ E.starts c ↔ b ∈ D.starts c := by
  rw [starts,starts,mem_minima,mem_minima]
  cases c
  · exact D.last_equiv E e b
  exact D.first_equiv E e b

theorem sites_equiv (e : D.A=E.A) (i : D.Area) (b : D.Block) :
    D.blockEquiv E e b ∈ E.sites (D.areaEquiv E e i) ↔ b ∈ D.sites i := by
  rw [E.atSite,D.atSite,D.area_fixed]
  refine exists_congr fun v => and_congr_right fun h => ?_
  rw [← D.lab_equiv E e (D.site_sub i h)]
  exact (D.blockEquiv E e).injective.eq_iff

theorem ports_equiv (e : D.A=E.A) (c : Bool) (i : D.Area) (b : D.Block) :
    D.blockEquiv E e b ∈ E.ports c (D.areaEquiv E e i) ↔ b ∈ D.ports c i := by
  rw [E.atPort,D.atPort,D.sites_equiv,D.starts_equiv]

theorem incidence_iff (e : D.A=E.A) (i : D.Area) (t : D.Gate) :
    D.gateEquiv E e t ∈ E.split.neighbors (D.areaEquiv E e i) ↔ t ∈ D.split.neighbors i := by
  rw [← E.near,← D.near]
  exact D.sites_equiv E e i t.val

theorem adjacent_iff (e : D.A=E.A) (t : D.Gate) (i : D.Area) :
    D.areaEquiv E e i ∈ E.adjacentAreas (D.gateEquiv E e t) ↔ i ∈ D.adjacentAreas t := by
  rw [E.at_area,D.at_area,D.incidence_iff]

theorem region_number (e : D.A=E.A) (t : D.Gate) :
    E.numRegion (D.gateEquiv E e t)=D.numRegion t := by
  rw [← E.area_card,← D.area_card]
  exact (card_equiv (D.areaEquiv E e) (fun i => (D.adjacent_iff E e t i).symm)).symm

theorem joint_equiv (e : D.A=E.A) (i : D.Area) (t : D.Gate) :
    D.gateEquiv E e t ∈ E.joint (D.areaEquiv E e i) ↔ t ∈ D.joint i := by
  rw [E.at_joint,D.at_joint,D.incidence_iff,D.region_number]

theorem near_equiv (e : D.A=E.A) (i : D.Area) (t : D.Gate) :
    D.gateEquiv E e t ∈ (E.sector (D.areaEquiv E e i)).near ↔ t ∈ (D.sector i).near :=
  D.incidence_iff E e i t

theorem sight_raw (i : D.Area) (t : D.Gate) :
    (D.sector i).sight t=contact (D.terminals.set t) i.val := rfl

theorem same_sight (e : D.A=E.A) (i : D.Area) (t : D.Gate) :
    (E.sector (D.areaEquiv E e i)).sight (D.gateEquiv E e t)=(D.sector i).sight t := by
  rw [D.sight_raw,E.sight_raw]
  exact congrArg₂ contact (D.intrinsic_rooms E e t) (D.area_fixed E e i)

theorem same_eyes (e : D.A=E.A) (i : D.Area) :
    E.eyes (D.areaEquiv E e i)=D.eyes i := by
  ext p
  rw [eyes,eyes,Sector.in_visible,Sector.in_visible]
  constructor
  · rintro ⟨u,t,v⟩
    obtain ⟨y,rfl⟩ := (D.gateEquiv E e).surjective u
    rw [D.same_sight] at v
    exact ⟨_,(D.near_equiv E e i y).mp t,v⟩
  rintro ⟨t,x,y⟩
  exact ⟨_,(D.near_equiv E e i t).mpr x,by rw [D.same_sight];exact y⟩

theorem clip_same (e : D.A=E.A) (i : D.Area) : E.clip (D.areaEquiv E e i)=D.clip i := by
  rw [clip,clip,D.area_fixed,D.same_eyes]

end Hex.Honey.World
