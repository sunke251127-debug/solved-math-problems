import NonaBond
import OneSocket
import ChartLimb

/-! A port which can be reset to one colour is held in every matching.
Consequently BaseCost can be pushed through any chart. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S X : Finset Pt} {P Q : Patch} {f g : State} {v : V}
variable {k : ℕ} {b c : Bool} {U Z : Finset V}

theorem Permits.keeps (z : Permits P U b) : Held P U := by
  let f : State := fun v => if v ∈ U then b else !b
  have m := z _ (legal_const P (!b)) f (fun _ _ h => if_neg h) (fun _ h => if_pos h)
  intro p q h
  have w := m.2 _ _ h
  unfold f at w
  by_cases i : B p ∈ U <;> by_cases j : W q ∈ U <;> cases b <;> simp [i,j] at w ⊢

namespace Chart
variable (F : Chart c)

theorem permits_map (p : P.C=areaOf A) (e : Q.C=areaOf (A.image F.f))
    (m : Perfect P) (n : Perfect Q) (h : Permits P U b) :
    Permits Q (U.image F.point) (recolour c b) := by
  have r : P.C=areaOf ((A.image F.f).image F.inverse.f) := by rwa [F.unimage]
  intro f u g t z
  have j : Legal P (F.pullState g) := by
    apply h _ (F.legal_pull p e m n u)
    · intro v w i
      have o : F.point v ∉ (U).image F.point :=
        by
          intro s
          obtain ⟨w,a,r⟩ := mem_image.mp s
          exact i (F.point_inj r ▸ a)
      rw [pullState,pullState,t _ ((F.live_image p e).mpr w) o]
    intro v i
    rw [pullState,z _ (mem_image_of_mem _ i),recolour_twice]
  apply (F.inverse.legal_pull e r n m j).eqOn n
  intro v _
  rw [pullState,pullState,F.repoint,recolour_twice]

theorem held_at_map (p : P.C=areaOf A) (e : Q.C=areaOf (A.image F.f))
    (m : Perfect P) (n : Perfect Q)
    (l : HeldAt P U k (F.pullState f)) : HeldAt Q (U.image F.point) k f := by
  have r : P.C=areaOf ((A.image F.f).image F.inverse.f) := by rwa [F.unimage]
  intro L g
  obtain ⟨y,w,o,⟨v,t,x⟩,s⟩ := l (L.image F.inverse.point)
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

theorem base_map (a : BaseCost A S b k) :
    BaseCost (A.image F.f) (S.image F.f) (recolour c b) k := by
  obtain ⟨P,p,m,_,h,l⟩ := a.witness
  have pm : HasPerfect A := by
    rcases P with ⟨X,M⟩
    change X=_ at p
    subst X
    exact ⟨M,m⟩
  obtain ⟨N,n⟩ := F.perfect pm
  let Q : Patch := ⟨areaOf (A.image F.f),N⟩
  have e : Q.C=areaOf (A.image F.f) := rfl
  refine ⟨flat_iff_holeFree.mpr (F.hex (flat_iff_holeFree.mp a.flat)),
    flat_iff_holeFree.mpr (F.hex (flat_iff_holeFree.mp a.one)),
    image_mono F.f a.sub,?_⟩
  rw [← F.verts_image]
  have pm' := F.permits_map p e m n h
  refine ⟨Q,e,n,pm'.keeps,pm',?_⟩
  intro f u
  exact F.held_at_map p e m n (l _ (F.legal_pull p e m n u))

end Chart

structure LockedArm (S X : Finset Pt) (b : Bool) (k : ℕ) : Prop where
  pin : BaseCost (S ∪ X) S b k
  clear : Disjoint S X

theorem LockedArm.map (h : LockedArm S X b k) (F : Chart c) :
    LockedArm (S.image F.f) (X.image F.f) (recolour c b) k := by
  constructor
  · rw [← image_union]
    exact F.base_map h.pin
  apply disjoint_left.mpr
  intro v x y
  obtain ⟨u,i,rfl⟩ := mem_image.mp x
  obtain ⟨w,z,g⟩ := mem_image.mp y
  exact disjoint_left.mp h.clear i (F.inj g ▸ z)

end Hex.Honey
