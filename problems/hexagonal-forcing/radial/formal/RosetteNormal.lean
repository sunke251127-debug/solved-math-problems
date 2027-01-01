import RosetteMove
import RosetteLink
import RosetteRigid

/-! A unique orientation obtained from the center is a complete invariant of the whole geometry. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
open Grow.Rosette

structure FixedFrame (D : World) (r : D.Area) (k : ℕ) {c : Bool} (F : Chart c) : Prop where
  core : Core D r k
  base : D.centerPatch r=kernelCells.image F.f
  fitted : starter.image F.f ⊆ D.A

def Normalized (A : Finset Pt) (k : ℕ) (B : Finset Pt) : Prop :=
  ∃ D : World, ∃ r : D.Area, ∃ c, ∃ F : Chart c,
    A=D.A ∧ FixedFrame D r k F ∧ B=D.A.image F.inverse.f

variable {A B X Y : Finset Pt} {c d : Bool} {F : Chart c} {G : Chart d}

theorem FixedFrame.axis (p : FixedFrame D r k F)
    {r' : E.Area} (q : FixedFrame E r' k G) {u : Bool} {U : Chart u}
    (s : E.A=D.A.image U.f) : (U.comp F).f=G.f := by
  apply unique_axes
  rw [← q.base,p.core.patch_eq q.core s,p.base,image_image]
  rfl

theorem FixedFrame.trivial (p : FixedFrame D r k F)
    (s : D.A=D.A.image G.f) : ∀ x, G.f x=x := by
  intro x
  obtain ⟨y,rfl⟩ := F.onto x
  exact congrFun (p.axis p s) y

theorem Normalized.starter_in (p : Normalized A k B) :
    starter ⊆ B := by
  obtain ⟨D,r,c,F,_,s,rfl⟩ := p
  intro x h
  exact mem_image.mpr ⟨_,s.fitted (mem_image_of_mem _ h),F.undo x⟩

theorem Normalized.congruent (p : Normalized A k B) : Congruent A B := by
  obtain ⟨D,r,c,F,rfl,_,rfl⟩ := p
  exact ⟨_,F.inverse,rfl⟩

theorem Normalized.eq_iff (p : Normalized A k X) (q : Normalized B k Y) :
    X=Y ↔ Congruent A B := by
  constructor
  · rintro rfl
    exact p.congruent.trans q.congruent.symm
  obtain ⟨D,r,c,F,rfl,p,rfl⟩ := p
  obtain ⟨E,t,d,G,rfl,q,rfl⟩ := q
  rintro ⟨e,U,h⟩
  have v := p.axis q h
  rw [h,image_image]
  refine congrArg (fun a => D.A.image a) (funext fun x => ?_)
  obtain ⟨y,rfl⟩ := F.onto x
  change F.inverse.f (F.f y)=G.inverse.f (U.f (F.f y))
  rw [show U.f (F.f y)=G.f y from congrFun v y,G.undo,F.undo]

theorem Normalized.unique (p : Normalized A k X) (q : Normalized A k Y) :
    X=Y := (p.eq_iff q).mpr (Congruent.refl _)

theorem Normalized.rigid (p : Normalized A k X) (s : A=A.image G.f) :
    ∀ x, G.f x=x := by
  obtain ⟨D,r,c,F,rfl,a,_⟩ := p
  exact a.trivial s

end Forests
end Hex.Honey
