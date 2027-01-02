import LarkSocket
import BudMask

/-! A certified 15-cell patch with its 31-cell leaf retains nine private ends and an internal 33-cell side. Both certificates are supported away from the input contact. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Lark
open Shores Grow Grow.Saddle Grow.Saddle.Gauge
variable {A B S T X : Finset Pt} {p : Pt} {C D E K R : List Pt} {s : Seat} {J : List Seat}

structure Start (C R : List Pt) (s : Seat) : Prop where
  joint : Coupler C.toFinset R.toFinset (Grow.Saddle.cap s) (tint s.2) 1
  sub : basePair.toFinset ⊆ R.toFinset
  contact : Posts C s
  tips : Yield C.toFinset (C.toFinset \ (Grow.Saddle.cap s ∪ basePair.toFinset)) 2 2

theorem start (g : Coupler C.toFinset R.toFinset (Grow.Saddle.cap s) (tint s.2) 1)
    (h : basePair.toFinset ⊆ R.toFinset) (q : Posts C s)
    (y : Buds C (C.toFinset \ (Grow.Saddle.cap s ∪ basePair.toFinset)) 2 J) : Start C R s :=
  ⟨g,h,q,y.all⟩

structure Tall (D : List Pt) : Prop where
  cost : BranchCredit basePair.toFinset D.toFinset true 5
  prints : Hooks 0 basePair.toFinset D.toFinset
  tip : Yield (basePair.toFinset ∪ D.toFinset) D.toFinset 33 1
  nine : Yield (basePair.toFinset ∪ D.toFinset) D.toFinset 2 9

theorem gifts (sub : T ⊆ A) (sep : Disjoint T S) (v : Slot A T p)
    (b : Yield A (A \ (T ∪ S)) 2 2) (u : Yield (T ∪ X) X 2 7)
    (h : Hooks p T X) (e : Apart (A \ T) X) (d : Disjoint A X)
    (t : Meets (T ∪ X)) (w : (T ∪ X).card=33) (f : S ⊆ A)
    (eq : S ∪ B=A ∪ X) :
    Yield (S ∪ B) B 33 1 ∧ Yield (S ∪ B) B 2 9 := by
  rw [eq]
  have ex : Apart X ∅ := fun _ _ _ m => (notMem_empty _ m).elim
  have ray : Ray (A ∪ X) T X := by
    have a := v.ray (T:=∅) sub (fun _ _ _ m => (notMem_empty _ m).elim)
      h e (fun _ _ _ m => (notMem_empty _ m).elim) ex t
    simpa using a
  have keep : T ∪ X ⊆ B := by
    intro z hz
    have a := (show T ∪ X ⊆ S ∪ B by rw [eq]; exact union_subset_union sub (Subset.refl _)) hz
    exact (mem_union.mp a).resolve_left fun r => (mem_union.mp hz).elim
      (fun k => disjoint_left.mp sep k r) (fun k => disjoint_left.mp d (f r) k)
  refine ⟨⟨{T ∪ X},by simp,?_⟩,?_⟩
  · intro F m
    obtain rfl := mem_singleton.mp m
    exact ⟨ray.here w,keep⟩
  have y : Yield (A ∪ X) X 2 7 := by simpa using u.limb sub e ex
  have z : Yield (A ∪ X) (A \ (T ∪ S)) 2 2 := by
    refine b.extend subset_union_left ?_
    intro x i y j
    obtain ⟨o,m⟩ := mem_sdiff.mp i
    obtain ⟨g,n⟩ := mem_sdiff.mp j
    exact e x (mem_sdiff.mpr ⟨o,fun k => m (mem_union_left _ k)⟩) y
      ((mem_union.mp g).resolve_left n)
  refine (z.sum y (Disjoint.mono_left sdiff_subset d) (by decide)).widen ?_
  apply union_subset _ (subset_union_right.trans keep)
  intro x i
  obtain ⟨o,m⟩ := mem_sdiff.mp i
  have a : x ∈ S ∪ B := by rw [eq];exact mem_union_left _ o
  exact (mem_union.mp a).resolve_left (fun r => m (mem_union_right _ r))

theorem tall (z : Start C K s) (l : EndProof E 4 7)
    (w : (turned s E).toFinset.card=31) (a : Apart (C.toFinset \ Grow.Saddle.cap s) (turned s E).toFinset)
    (d : Disjoint basePair.toFinset D.toFinset)
    (q : basePair.toFinset ∪ D.toFinset=C.toFinset ∪ (turned s E).toFinset)
    (p : Hooks 0 basePair.toFinset D.toFinset) : Tall D := by
  have f := l.price.turn s
  have h := z.joint
  have m := gifts h.sub (Disjoint.mono_right z.sub h.sep.disj) z.contact.slot
    z.tips (l.turn s) (l.hooks.turn s) a (disjoint_patch f.clear a) f.flat.linked
    (by rw [Grow.Saddle.cap,card_union_of_disjoint f.clear,w];exact congrArg (· + 31) z.contact.2.2.2.2)
    (z.sub.trans h.ext) q
  exact ⟨h.extend f a z.sub d q,p,m.1,m.2⟩

end Lark
end Hex.Honey
