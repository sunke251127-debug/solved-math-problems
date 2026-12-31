import DuoMark

/-! A local certificate works for every perfect matching of every placement. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {A S X Y : Finset Pt} {b c : Bool} {p : Pt} {P Q : Patch}

namespace Chart
variable (F : Chart c)

theorem separate_verts (z : Disjoint (verts X) (verts Y)) :
    Disjoint (verts (X.image F.f)) (verts (Y.image F.f)) := by
  rw [← F.verts_image,← F.verts_image]
  apply disjoint_left.mpr
  intro v x y
  obtain ⟨u,i,rfl⟩ := mem_image.mp x
  obtain ⟨w,a,g⟩ := mem_image.mp y
  exact disjoint_left.mp z i (F.point_inj g ▸ a)

variable (d : P.C=areaOf A) (e : Q.C=areaOf (A.image F.f))
    (m : Perfect P) (n : Perfect Q)
include d e m n

theorem varies_map (h : Varies P p) : Varies Q (F.f p) := by
  obtain ⟨t,f,l,v,r,w,u,z⟩ := h
  have q : P.C=areaOf ((A.image F.f).image F.inverse.f) := by rwa [F.unimage]
  rw [d] at t
  refine ⟨?_,_,F.inverse.legal_pull e q n m l,F.point v,?_,F.point w,?_,?_⟩
  · rw [e]
    exact mem_image_of_mem _ t
  · rw [← F.corners_image]
    exact mem_image_of_mem _ r
  · rw [← F.corners_image]
    exact mem_image_of_mem _ u
  rw [pullState,pullState,F.unpoint,F.unpoint]
  exact mt (recolour_same (c:=c)).mp z

theorem spoke_map (h : Spoke P p X) : Spoke Q (F.f p) (X.image F.f) := by
  obtain ⟨y,a,r,x,l,z⟩ := h
  exact ⟨F.f y,F.adj a,F.varies_map d e m n r,_,mem_image_of_mem _ l,F.adj z⟩

theorem side_map (h : SideEnd P X b) :
    SideEnd Q (X.image F.f) (recolour c b) := by
  refine ⟨by rw [card_image_of_injective _ F.inj,h.size],?_,?_,?_⟩
  · intro v w
    obtain ⟨p,x,rfl⟩ := mem_image.mp w
    rw [e]
    have k := h.sub p x
    rw [d] at k
    exact mem_image_of_mem _ k
  · rw [← F.verts_image]
    exact F.uniform_map d e m n h.same
  rw [← F.verts_image]
  exact F.permits_map d e m n h.reset

theorem mark_map (h : BranchMark P S b) :
    BranchMark Q (S.image F.f) (recolour c b) := by
  obtain ⟨X,Y,p,l,r,s,t,g,x,v,w,u⟩ := h
  exact ⟨_,_,_,F.side_map d e m n l,F.side_map d e m n r,F.separate_verts s,
    F.separate_verts t,F.separate_verts g,F.varies_map d e m n x,F.spoke_map d e m n v,
    F.spoke_map d e m n w,F.spoke_map d e m n u⟩

end Chart
open Grow

def MarkedLimb (S X : Finset Pt) (b : Bool) :=
  ∃ P : Patch, P.C=areaOf (S ∪ X) ∧ Perfect P ∧ BranchMark P S b

theorem MarkedLimb.map (h : MarkedLimb S X b) (F : Chart c) :
    MarkedExtension (S.image F.f) (X.image F.f) (recolour c b) := by
  obtain ⟨P,d,m,v⟩ := h
  intro Q e n
  rw [← image_union] at e
  exact F.mark_map d e m n v

theorem MarkedLimb.turn {L : List Pt} (s : Seat)
    (h : MarkedLimb basePair.toFinset L.toFinset false) :
    MarkedExtension (Seat.cap s).toFinset (turned s L).toFinset (!tint s.2) := by
  have u := h.map s.pose.chart
  rw [funext s.pose.action,← map_list,← map_list] at u
  have a : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [a] at u
  have g : recolour (!tint s.pose.turn) false=(!tint s.2) := by
    simp [recolour,Seat.pose]
  rw [g] at u
  exact u

end Hex.Honey
