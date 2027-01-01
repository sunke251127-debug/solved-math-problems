import RosetteResult
import DirectDouble

/-! A canonical geometry is a fixed point of the intrinsic normalization. Each direct and reflected placement is included in the original family. -/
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

variable {A B X Y : Finset Pt} {C : Finset (Finset Pt)}

def Entry (k : ℕ) (T : Multiset ℕ) (A : Finset Pt) :=
  Optimal A k ∧ ∀ m, (Shores.read A m).card=Radial.query m T

theorem Entry.carry (c : Congruent A B) (p : Entry k T A) : Entry k T B := by
  refine ⟨c.convey p.1,?_⟩
  obtain ⟨d,F,rfl⟩ := c
  intro m
  rw [Shores.read_move,card_image_of_injective,p.2]
  intro U V e
  exact (F.unimage U).symm.trans ((congrArg (fun x => x.image F.inverse.f) e).trans
    (F.unimage V))

theorem Entry.frame (p : Entry k T A) (l : 1≤k) (a : AmbiguousRecord k Z T) :
    ∃! X, Normalized A k X := by
  obtain ⟨M,b⟩ := p.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr p.1.1,b⟩
  exact normal_for_record (D:=D) l a p.1 p.2

theorem Entry.plain (p : Entry k T A) (l : 1≤k) (a : AmbiguousRecord k Z T) :
    Asymmetric A := by
  obtain ⟨_,r,_⟩ := p.frame l a
  intro g h
  rw [← funext g.action] at h ⊢
  exact r.rigid h

theorem Entry.fixed (p : Entry k T A) (l : 1≤k) (a : AmbiguousRecord k Z T)
    (m : Normalized A k X) : Entry k T X ∧ Normalized X k X := by
  have q := Entry.carry m.congruent p
  obtain ⟨Y,h,_⟩ := q.frame l a
  rw [← (m.eq_iff h).mpr m.congruent] at h
  exact ⟨q,h⟩

def ExactFrames (k : ℕ) (T : Multiset ℕ) (C : Finset (Finset Pt)) :=
  ∀ A, A ∈ C ↔ Entry k T A ∧ Normalized A k A

theorem ExactFrames.unique {C' : Finset (Finset Pt)}
    (p : ExactFrames k T C) (q : ExactFrames k T C') : C=C' := by
  ext A
  exact (p A).trans (q A).symm

theorem ExactFrames.contains (p : ExactFrames k T C) (h : X ∈ C) : starter ⊆ X :=
  ((p X).mp h).2.starter_in

end Forests
end Hex.Honey
