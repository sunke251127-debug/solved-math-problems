import CoveJoint

/-! A resettable port stays resettable under changes of frame. Enlarging it by a rigid patch gives an ordinary limb with the same price. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

variable {S X Y T : Finset Pt} {b c : Bool}

namespace Chart
variable (F : Chart c)

theorem reset_map (a : ResetCost S A b k) :
    ResetCost (S.image F.f) (A.image F.f) (recolour c b) k := by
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
  refine ⟨Q,e,n,F.permits_map p e m n h,?_⟩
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

theorem ResetCost.extend (a : ResetCost S X b k) (z : RigidPatch (S ∪ Y))
    (s : Flat S) (p : Apart X Y) (v : T ⊆ S ∪ Y) (d : Disjoint T B)
    (e : T ∪ B=(S ∪ X) ∪ (S ∪ Y)) : Limb T B b k := by
  have h := CommonDisk.meet (A:=S ∪ X) s subset_union_left
    (p.sub (show (S ∪ X) \ S ⊆ X from fun _ m => (mem_union.mp (mem_sdiff.mp m).1).resolve_left
      (mem_sdiff.mp m).2))
  obtain ⟨P,j,t,l,r⟩ := a.witness
  obtain ⟨Q,f,m,o⟩ := z.solid
  have hq (i) (w : i ∈ verts S) : Live Q.C i := by
    rw [f,← live_repr]
    exact verts_mono subset_union_left w
  have w := h.overlap_at j f t m l.keeps
    (fun b y i x q g => o b y _ (hq i x) _ (hq q g))
  refine ⟨e.symm ▸ h.join a.flat z.flat,d,_,(overlay_cells j f).trans (congrArg areaOf e.symm),
    w.perfect,w.rigid ?_ ?_ o r⟩
  · obtain ⟨x,u⟩ := s.non
    exact ⟨corner x 0,mem_verts.mpr ⟨_,u,mem_corners.mpr ⟨0,rfl⟩⟩⟩
  intro i l
  rw [f,← live_repr]
  exact verts_mono v l

end Hex.Honey
