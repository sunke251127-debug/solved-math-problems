import HarborExtend

/-! Only the first 35 cells can affect the seam. Induction adds the same translated slab to all prefixes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

structure Suffix (S : Finset Pt) : Prop where
  cover : slab ⊆ S
  far : ∀ x ∈ S, x ∉ slab → 12<x.1

theorem Suffix.line (w : Suffix S) : lineStart (areaOf S) 0 := by
  refine ⟨w.cover front_bound.1,?_⟩
  intro x m
  by_cases h : x ∈ slab
  · exact front_bound.2 x h
  have v := w.far x m h
  simp only [Prod.fst_zero]
  omega

theorem Suffix.more (w : Suffix S) (h : 12≤o.1) :
    Suffix (S ∪ translated slab o) := by
  refine ⟨w.cover.trans subset_union_left,?_⟩
  intro x m e
  rcases mem_union.mp m with v|v
  · exact w.far x v e
  obtain ⟨y,i,rfl⟩ := mem_image.mp v
  have k := (front_bound.2 y i).1
  simp only [Prod.fst_zero,Prod.fst_add] at k ⊢
  omega

theorem suffix (n : ℕ) :
    ∃ S o, Suffix S ∧ 12≤o.1 ∧
      ∀ A, Start A → Ready (A ∪ S) (119+35*(n+1)) (14+4*(n+1)) o := by
  induction n with
  | zero =>
    refine ⟨slab,rise,⟨Subset.rfl,fun x m e => (e m).elim⟩,le_rfl,?_⟩
    intro A a
    have t : translated slab 0=slab := by simp [translated]
    have z := Ready.extend (A:=A) (h:=119) (k:=14) (o:=0) a
    rw [t,add_zero] at z
    exact z
  | succ n ih =>
    obtain ⟨S,o,w,m,h⟩ := ih
    refine ⟨_,rise+o,w.more m,by simp only [Prod.fst_add,rise];omega,?_⟩
    intro A a
    have z := (h A a).extend
    rw [union_assoc] at z
    rw [Nat.mul_succ 35 (n+1),Nat.mul_succ 4 (n+1),← Nat.add_assoc,← Nat.add_assoc]
    exact z

theorem tails (n : ℕ) :
    ∃ S, Suffix S ∧ ∀ A, Start A → Optimal (A ∪ insert 0 S) (14+4*(n+1)) := by
  obtain ⟨S,o,w,_,h⟩ := suffix n
  refine ⟨S,w,fun A a => ?_⟩
  have v : (0 : Pt) ∈ A := a.bound.1
  rw [union_insert,insert_eq_of_mem (mem_union_left _ v)]
  exact (h A a).opt

end Harbors

end Hex.Honey
