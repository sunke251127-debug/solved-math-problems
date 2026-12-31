import TrineRetract

/-! Small certificates for identifying *entire* rooms and regions
in the original prefix of every member of an infinite family. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k : ℕ} {T : QuotientData h n m d} {R : Matrix m}
  {A S : List Pt} {o p : Pt} {D : World} {x y : Fin m}

def ListedEnd (R : Matrix m) (x : Fin m) :=
  (∀ y, (R.up y).testBit x.val=false) ∨ (∀ y : Fin m, (R.up x).testBit y.val=false)

theorem ListedEnd.extreme (e : ListedEnd R x) : First R.rel x ∨ First (Rev R.rel) x := by
  rcases e with v|v
  · left
    intro a n
    exact n.resolve_right (fun h => Bool.false_ne_true ((v a).symm.trans h))
  right
  intro a n
  exact (n.resolve_right (fun h => Bool.false_ne_true ((v a).symm.trans h))).symm

def ListedRoom (A : List Pt) (R : Matrix m) (f : V → Fin m) (o : Pt)
    (x : Fin m) (S : List Pt) : Prop :=
  ListedEnd R x ∧ x≠f (B o) ∧
  (∀ z ∈ S, z ∈ A) ∧ (∀ z ∈ A, z ∈ S ↔ ∀ j : I, f (corner z j)=x)

namespace TrineCopy
variable (a : TrineCopy T A R o D)
include a

theorem room_left (away : x≠T.block (B o)) {z : Pt}
    (b : z ∈ D.room (oldBlock T D x)) : z ∈ A := by
  have m : B z ∈ (oldBlock T D x).val := by
    apply (D.inRoom.mp b).2
    have y : corner z 0=B z := by change (true,z+0)=B z; rw [add_zero]; rfl
    exact y ▸ has_corner z 0
  obtain ⟨g,w⟩ := D.labelled.mp m
  obtain ⟨u,e⟩ := a.representative x
  have r := a.pull g u (by rw [w];exact D.law.refl _)
  have s := a.pull u g (by rw [w];exact D.law.refl _)
  have k := (a.law.anti r s).trans e
  have l : Live T.inside (B z) := by
    by_contra t
    rw [backLabel,if_neg t] at k
    exact away k.symm
  obtain ⟨p,d,h,⟨_,d2,_,_⟩,v⟩ := limits l
  have := (a.edge.2 _ h).1
  change z=p+d at v
  have j := a.left z (D.room_sub _ b) (by rw [v,Prod.fst_add];omega)
  rw [a.sites] at j
  exact List.mem_toFinset.mp j

theorem entire_room (b : ListedRoom A R T.block o x S) :
    ∃ t : D.Gate, t.val=oldBlock T D x ∧ D.room t.val=S.toFinset := by
  refine ⟨⟨_,D.inTops.mpr ((a.extremal b.2.1).mpr b.1.extreme)⟩,rfl,?_⟩
  change D.room (oldBlock T D x)=_
  ext z
  rw [List.mem_toFinset]
  constructor
  · intro m
    have y := a.room_left b.2.1 m
    exact (b.2.2.2 z y).mpr ((a.room_at y).mp m)
  intro m
  have y := b.2.2.1 z m
  exact (a.room_at y).mpr ((b.2.2.2 z y).mp m)

end TrineCopy

def linkedList : List Pt → Bool
  | [] => true
  | [_] => true
  | z::y::l => (y::l).any (fun v => decide (∃ j : I, v+dir j=z)) && linkedList (y::l)

theorem linked_meets (h : linkedList S=true) : Meets S.toFinset := by
  induction S with
  | nil =>
    intro P _ u e
    simp at e
  | cons z l ih =>
    cases l with
    | nil =>
      intro P _ u e p v q
      simp only [List.mem_toFinset,List.mem_singleton] at e q
      rw [q,← e]
      exact p
    | cons y l =>
      rw [linkedList,Bool.and_eq_true,List.any_eq_true] at h
      obtain ⟨⟨v,m,b⟩,g⟩ := h
      rw [List.toFinset_cons]
      exact (ih g).add (List.mem_toFinset.mpr m) (of_decide_eq_true b)

def ListedRegion (A : List Pt) (R : Matrix m) (f : V → Fin m) (o : Pt)
    (S : List Pt) : Prop :=
  linkedList S=true ∧ S≠[] ∧
  ∀ z ∈ S, z ∈ A ∧ z.1<o.1 ∧ (∃ i j : I, f (corner z i)≠f (corner z j)) ∧
    ∀ i : I, (z+dir i) ∈ A → (z+dir i) ∉ S →
      f (corner (z+dir i) 0)≠f (B o) ∧ ListedEnd R (f (corner (z+dir i) 0)) ∧
      ∀ j : I, f (corner (z+dir i) j)=f (corner (z+dir i) 0)

end Hex.Honey
