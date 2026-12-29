import NonaAnchor
import TurnCredit

/-! State-dependent charging at a common terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {A D S T X Y Z : Finset Pt} {b c : Bool} {k l m n : ℕ}
   {P Q : Patch} {U W : Finset V} {f : State}

/-- Cost if the whole port has the reset colour, or if it does not. -/
noncomputable def price (U : Finset V) (b : Bool) (k l : ℕ) (f : State) : ℕ :=
  if toll U b f=0 then k else l

theorem same_price (h : UniformOn P W) (m : Legal P f)
    (i : U ⊆ W) (x : U.Nonempty) : price U b k l f=price W b k l f := by
  have e : (∀ v ∈ U, f v=b) ↔ (∀ v ∈ W, f v=b) := by
    refine ⟨?_,fun t v a => t _ (i a)⟩
    intro y v p
    obtain ⟨u,s⟩ := x
    exact (h _ m v p u (i s)).trans (y u s)
  simp only [price,toll,e]

structure PricedArm (S X : Finset Pt) (b : Bool) (k l : ℕ) : Prop where
  flat : Flat (S ∪ X)
  one : Flat S
  clear : Disjoint S X
  present : (verts S).Nonempty
  witness : ∃ P : Patch, P.C=areaOf (S ∪ X) ∧ Perfect P ∧ Permits P (verts S) b ∧
    UniformOn P (verts S) ∧
    ∀ f, Legal P f → HeldAt P (verts S) (price (verts S) b k l f) f

namespace Chart
variable (F : Chart c)

theorem uniform_map (p : P.C=areaOf A) (e : Q.C=areaOf (A.image F.f))
    (m : Perfect P) (n : Perfect Q) (h : UniformOn P U) :
    UniformOn Q (U.image F.point) := by
  intro f u v hv w hw
  obtain ⟨i,t,rfl⟩ := mem_image.mp hv
  obtain ⟨j,z,rfl⟩ := mem_image.mp hw
  exact (recolour_same (c:=c)).mp (h _ (F.legal_pull p e m n u) _ t _ z)

theorem price_map (a : PricedArm S X b k l) :
    PricedArm (S.image F.f) (X.image F.f) (recolour c b) k l := by
  obtain ⟨P,p,m,t,o,h⟩ := a.witness
  have pm : HasPerfect (S ∪ X) := by
    rcases P with ⟨A,M⟩
    change A=_ at p
    subst A
    exact ⟨M,m⟩
  obtain ⟨N,n⟩ := F.perfect pm
  let Q : Patch := ⟨areaOf ((S ∪ X).image F.f),N⟩
  have e : Q.C=areaOf ((S ∪ X).image F.f) := rfl
  refine ⟨?_,flat_iff_holeFree.mpr (F.hex (flat_iff_holeFree.mp a.one)),?_,?_,?_⟩
  · rw [← image_union]
    exact flat_iff_holeFree.mpr (F.hex (flat_iff_holeFree.mp a.flat))
  · apply disjoint_left.mpr
    intro v x y
    obtain ⟨u,i,rfl⟩ := mem_image.mp x
    obtain ⟨w,z,g⟩ := mem_image.mp y
    exact disjoint_left.mp a.clear i (F.inj g ▸ z)
  · rw [← F.verts_image]
    exact a.present.image _
  rw [← image_union,← F.verts_image]
  refine ⟨Q,e,n,F.permits_map p e m n t,F.uniform_map p e m n o,?_⟩
  intro f u
  have r := F.held_at_map p e m n (h _ (F.legal_pull p e m n u))
  simp only [price,F.pull_toll] at r
  exact r

end Chart

open Grow
variable {L : List Pt}
theorem PricedArm.turn (s : Seat) (h : PricedArm basePair.toFinset L.toFinset true k l) :
    PricedArm (Seat.cap s).toFinset (turned s L).toFinset (tint s.2) k l := by
  have u := s.pose.chart.price_map h
  rw [funext s.pose.action,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [e] at u
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by
    simp [recolour,Seat.pose]
  rw [g] at u
  exact u

end Hex.Honey
