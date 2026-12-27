import TwoSocket
import RegionKey

/-! A port may be transported through a reflection or a colour swap.
Neither the matching nor any quotient indices need to be transported. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A D S T : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V}

namespace Chart
variable (F : Chart c)

def pullState (f : State) : State := fun v => recolour c (f (F.point v))

theorem live_image (p : P.C=areaOf A) (q : Q.C=areaOf (A.image F.f)) :
    Live Q.C (F.point v) ↔ Live P.C v := by
  rw [p,q,← live_repr,← live_repr,← F.verts_image]
  constructor
  · intro t
    obtain ⟨w,h,g⟩ := mem_image.mp t
    exact F.point_inj g ▸ h
  exact mem_image_of_mem _

theorem legal_pull (p : P.C=areaOf A) (q : Q.C=areaOf (A.image F.f))
    (a : Perfect P) (d : Perfect Q) (h : Legal Q f) :
    Legal P (F.pullState f) := by
  rcases P with ⟨X,M⟩
  rcases Q with ⟨Y,N⟩
  change X=_ at p
  change Y=_ at q
  subst X
  subst Y
  obtain ⟨Z,t,e⟩ := finite_write d h
  have m := F.inverse.maximum t
  rw [F.unimage] at m
  apply (finite_read a m).eqOn a
  intro v l
  have u : F.point v ∈ verts (A.image F.f) := by
    rw [← F.verts_image]
    exact mem_image_of_mem _ ((live_repr ..).mpr l)
  rw [pullState,← e _ u,← F.unpoint v]
  rw [F.repoint]
  exact (F.inverse.truth_map Z (F.point v)).symm

theorem limb_map (a : Limb S A b k) :
    Limb (S.image F.f) (A.image F.f) (recolour c b) k := by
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
    (card_image_le.trans_lt g)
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
end Hex.Honey
