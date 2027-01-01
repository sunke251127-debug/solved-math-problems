import TwigStep

/-! Independent locations for finite extensions. A prefix is allowed to consume less than the reserved set of cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}

structure Pipe (g : Pose) (X : Finset Pt) (n : ℕ) : Prop where
  branch : BranchCredit (outlet g).area X (outlet g).bit (4*n)
  mass : X.card=35*n

theorem Pipe.empty (g : Pose) : Pipe g ∅ 0 := by
  have v : ray g 0=∅ := rfl
  exact ⟨v ▸ arm_credit g 0,rfl⟩

structure Limb where
  port : Pose
  cells : Finset Pt
  nodes : ℕ
  sizes : Multiset ℕ

variable {r u : Pose} {e f : Limb} {L : List Limb}

def baseAt (A : Finset Pt) (g : Pose) :=
  (outlet g).area ⊆ A ∧ Bare A g

def freeAt (A : Finset Pt) (g : Pose) (X : Finset Pt) :=
  Apart (A \ (outlet g).area) X

def remote (e f : Limb) :=
  Apart (outlet e.port).area (outlet f.port).area ∧ Apart e.cells f.cells

structure Field (A : Finset Pt) (L : List Limb) : Prop where
  root : ∀ e ∈ L, baseAt A e.port
  gap : ∀ e ∈ L, freeAt A e.port e.cells
  separate : L.Pairwise remote

theorem Bare.expand (a : Bare A g) (s : Apart (outlet g).area X) :
    Bare (A ∪ X) g := by
  unfold Bare at *
  rw [← a,spots,spots,union_inter_distrib_right]
  rw [show X ∩ halo (outlet g).area=∅ from ?_,union_empty]
  apply eq_empty_of_forall_notMem
  intro x m
  obtain ⟨v,w⟩ := mem_inter.mp m
  obtain ⟨⟨y,i,h⟩,_⟩ := in_halo.mp w
  exact s _ i _ v (.inr h)

theorem Field.next (f : Field A (e::L)) (s : X ⊆ e.cells) : Field (A ∪ X) L := by
  have p := List.pairwise_cons.mp f.separate
  have roots (r) (m : r ∈ L) := f.root r (List.mem_cons_of_mem _ m)
  refine ⟨?_,?_,p.2⟩
  · intro r m
    have a := roots _ m
    have d := (p.1 _ m).1.disj
    refine ⟨a.1.trans subset_union_left,a.2.expand ?_⟩
    intro x h y l
    exact f.gap e List.mem_cons_self _ (mem_sdiff.mpr ⟨a.1 h,
      fun u => disjoint_left.mp d u h⟩) _ (s l)
  intro r m
  have v := f.gap _ (List.mem_cons_of_mem _ m)
  have w := (p.1 r m).2
  apply (v.symm.add (w.sub s).symm).symm.sub
  intro u b
  obtain ⟨a,h⟩ := mem_sdiff.mp b
  exact mem_union.mpr ((mem_union.mp a).imp_left (fun y => mem_sdiff.mpr ⟨y,h⟩))

def All (A : Finset Pt) (k : ℕ) : List Limb → Prop
  | [] => Optimal A k
  | e::L => ∀ X ⊆ e.cells, ∀ n, Pipe e.port X n → All (A ∪ X) (k+4*n) L

theorem All.base (h : All A k L) : Optimal A k := by
  induction L generalizing A k with
  | nil => exact h
  | cons e L ih =>
    have s := ih (h ∅ (empty_subset _) 0 (Pipe.empty _))
    simpa using s

structure Inlay (A : Finset Pt) (k : ℕ) (g : Pose) (X : Finset Pt) : Prop where
  low : 3≤k
  atPort : baseAt A g
  vacant : freeAt A g X
  accepts : ∀ Y ⊆ X, ∀ n, Pipe g Y n → Optimal (A ∪ Y) (k+4*n)

theorem Inlay.original (p : Inlay A k g X) : Optimal A k := by
  simpa using p.accepts _ (empty_subset _) 0 (Pipe.empty g)

theorem Field.first (f : Field A (e::L)) (l : 3≤k) (h : All A k (e::L)) :
    Inlay A k e.port e.cells :=
  ⟨l,f.root _ List.mem_cons_self,f.gap _ List.mem_cons_self,fun _ s _ b => (h _ s _ b).base⟩

end Radial
end Hex.Honey
