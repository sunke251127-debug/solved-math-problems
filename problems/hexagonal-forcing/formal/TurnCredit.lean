import Charged
import FrameReady

namespace Hex.Honey
open Finset
open scoped Classical
variable {A D S T : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V}

namespace Chart
variable (F : Chart c)

theorem pull_toll (f : State) :
    toll U b (F.pullState f) = toll (U.image F.point) (recolour c b) f := by
  have e : (∀ v ∈ U, F.pullState f v=b) ↔ (∀ v ∈ U.image F.point, f v=recolour c b) := by
    constructor
    · intro h v m
      obtain ⟨u,q,rfl⟩ := mem_image.mp m
      rw [← h u q,pullState,recolour_twice]
    intro h v m
    rw [pullState,h _ (mem_image_of_mem _ m),recolour_twice]
  simp only [toll,e]

theorem branch_map (a : BranchCredit S A b k) :
    BranchCredit (S.image F.f) (A.image F.f) (recolour c b) k := by
  obtain ⟨P,p,m,h,l⟩ := a.witness
  have pm : HasPerfect (S ∪ A) := by
    rcases P with ⟨X,M⟩
    change X=_ at p
    subst X
    exact ⟨M,m⟩
  obtain ⟨N,n⟩ := F.perfect pm
  let Q : Patch := ⟨areaOf ((S ∪ A).image F.f),N⟩
  have e : Q.C=areaOf ((S ∪ A).image F.f) := rfl
  have r : P.C=areaOf (((S ∪ A).image F.f).image F.inverse.f) := by rwa [F.unimage]
  refine ⟨?_,?_,?_⟩
  · rw [← image_union]
    exact flat_iff_holeFree.mpr (F.hex (flat_iff_holeFree.mp a.flat))
  · apply disjoint_left.mpr
    intro v x y
    obtain ⟨u,h,rfl⟩ := mem_image.mp x
    obtain ⟨w,z,g⟩ := mem_image.mp y
    exact disjoint_left.mp a.clear h (F.inj g ▸ z)
  rw [← image_union,← F.verts_image]
  refine ⟨Q,e,n,?_,?_⟩
  · intro f u v hv w hw
    obtain ⟨i,t,rfl⟩ := mem_image.mp hv
    obtain ⟨j,z,rfl⟩ := mem_image.mp hw
    exact (recolour_same (c:=c)).mp (h _ (F.legal_pull p e m n u) _ t _ z)
  intro f u L g
  obtain ⟨y,w,o,⟨v,t,x⟩,s⟩ := l _ (F.legal_pull p e m n u) (L.image F.inverse.point)
    (by rw [F.pull_toll];exact card_image_le.trans_lt g)
  refine ⟨_,F.inverse.legal_pull e r n m w,?_,⟨F.point v,(F.live_image p e).mpr t,?_⟩,?_⟩
  · intro j b a
    have z := o _ (mem_image_of_mem _ b) ((F.inverse.live_image e r).mpr a)
    rw [pullState,z,pullState,F.repoint,recolour_twice]
  · rw [pullState,F.unpoint]
    intro z
    apply x
    rw [pullState,← z,recolour_twice]
  rcases s with s|s
  · left
    intro i t
    obtain ⟨j,u,rfl⟩ := mem_image.mp t
    rw [pullState,F.unpoint,s _ u,pullState,recolour_twice]
  right
  intro i t
  obtain ⟨j,u,rfl⟩ := mem_image.mp t
  rw [pullState,F.unpoint,s _ u]

end Chart
open Grow
variable {X : List Pt}
theorem BranchCredit.turn (s : Seat) (h : BranchCredit basePair.toFinset X.toFinset true k) :
    BranchCredit (Seat.cap s).toFinset (turned s X).toFinset (tint s.2) k := by
  have u := s.pose.chart.branch_map h
  rw [funext s.pose.action,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [e] at u
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by
    simp [recolour,Seat.pose]
  rw [g] at u
  exact u

end Hex.Honey
