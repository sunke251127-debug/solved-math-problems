import TailCheck
import EveryCore

/-! The two lists of cell indices witness set equality in both directions.
The test works for inputs of any length and never assumes uniqueness of
coordinates. -/
namespace Hex.Honey.Grow
open Finset

def indexes (A B : List Pt) (l : List ℕ) := review (fun p i => decide (B[i]?=some p)) A l

theorem indexes_sub {A B : List Pt} {l : List ℕ} (h : indexes A B l=true) :
    A.toFinset ⊆ B.toFinset := by
  intro p m
  obtain ⟨i,z⟩ := reviewed h (List.mem_toFinset.mp m)
  exact List.mem_toFinset.mpr (List.mem_of_getElem? (show B[i]?=some p from of_decide_eq_true z))

inductive MatchCase where
  | block (i j : ℕ)
  | land (n : ℕ) (g : Pose) (v w : List ℕ)

def checkPair (T : Stock) (H X Y : List Pt) : MatchCase → Bool
  | .block i j => bump X Y i j
  | .land n g v w =>
    match T[n]? with
    | none => false
    | some B =>
      let A := (H++X++Y).map g.map
      indexes A B v && indexes B A w

def PairTest (T : Stock) (H X Y : List Pt) : Prop :=
  Apart X.toFinset Y.toFinset → Within T (H.toFinset ∪ X.toFinset ∪ Y.toFinset)

variable {T S R : Stock} {H X Y : List Pt}
theorem pair_of_check {c : MatchCase} (r : checkPair T H X Y c=true) : PairTest T H X Y := by
  intro h
  cases c with
  | block i j => exact (bumped (X:=X) (Y:=Y) (i:=i) (j:=j) r h).elim
  | land n g v w =>
    rw [checkPair] at r
    split at r
    · contradiction
    next B p =>
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp r
      have e := Subset.antisymm (indexes_sub x) (indexes_sub y)
      refine ⟨B,List.mem_of_getElem? p,Congruent.symm (Congruent.pose_iff.mpr ⟨g,?_⟩)⟩
      rw [map_list,List.toFinset_append,List.toFinset_append] at e
      exact e.symm

def FitMatrix (T : Stock) (H : List Pt) (S R : Stock) :=
  OnStock (fun X => OnStock (PairTest T H X) R) S

theorem row_of_check {l : List MatchCase}
    (v : review (checkPair T H X) R l=true) : OnStock (PairTest T H X) R := by
  intro Y h
  obtain ⟨_,e⟩ := reviewed v h
  exact pair_of_check e

theorem joint_fit {A : Finset Pt} {c : Bool} (F : Chart c) (r : FitMatrix T H S R)
    {P Q W : Finset Pt} (e : P=H.toFinset.image F.f)
    (x : ∃ X ∈ S, Q=X.toFinset.image F.f) (y : ∃ Y ∈ R, W=Y.toFinset.image F.f)
    (d : Apart Q W) (u : A=P ∪ Q ∪ W) : Within T A := by
  obtain ⟨X,m,rfl⟩ := x
  obtain ⟨Y,g,rfl⟩ := y
  obtain ⟨L,l,v⟩ := r X m Y g (Apart.back F d)
  refine ⟨L,l,v.trans ⟨c,F,?_⟩⟩
  rw [u,e,image_union,image_union]
end Hex.Honey.Grow