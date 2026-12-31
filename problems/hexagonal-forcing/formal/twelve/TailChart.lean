import ReadyTail
import ChartLimb

/-! Move a prepared two-area piece by a lattice chart. Both the reset and the conditional pin bound survive the transport. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}
variable {k l m : ℕ} {Z J : Finset V} {f : State}


open Chart

theorem ReadyTail.move (a : ReadyTail A S b k) (F : Chart c) :
    ReadyTail (A.image F.f) (S.image F.f) (recolour c b) k := by
  obtain ⟨P,p,m,h,l⟩ := a.witness
  have pm : HasPerfect A := by
    rcases P with ⟨X,M⟩
    change X=_ at p
    subst X
    exact ⟨M,m⟩
  obtain ⟨N,n⟩ := F.perfect pm
  let Q : Patch := ⟨areaOf (A.image F.f),N⟩
  have e : Q.C=areaOf (A.image F.f) := rfl
  have r : P.C=areaOf ((A.image F.f).image F.inverse.f) := by rwa [F.unimage]
  refine ⟨flat_iff_holeFree.mpr (F.hex (flat_iff_holeFree.mp a.flat)),
    flat_iff_holeFree.mpr (F.hex (flat_iff_holeFree.mp a.one)),image_mono _ a.sub,?_⟩
  rw [← F.verts_image]
  refine ⟨Q,e,n,?_,?_⟩
  · intro f u g t w
    have i : Legal P (F.pullState g) := by
      apply h _ (F.legal_pull p e m n u)
      · intro v j k
        have a : F.point v ∉ (verts S).image F.point := by
          intro b
          obtain ⟨x,xs,z⟩ := mem_image.mp b
          exact k (F.point_inj z ▸ xs)
        rw [pullState,pullState,t _ ((F.live_image p e).mpr j) a]
      intro v j
      rw [pullState,w _ (mem_image_of_mem _ j),recolour_twice]
    apply (F.inverse.legal_pull e r n m i).eqOn n
    intro v _
    rw [pullState,pullState,F.repoint,recolour_twice]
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
  intro i t
  obtain ⟨j,u,rfl⟩ := mem_image.mp t
  rw [pullState,F.unpoint,s _ u,pullState,recolour_twice]

end Hex.Honey
