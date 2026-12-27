import MaskOrder
import FrontPoly
/-! A bottom-up witness of the compressed recurrence. Child indices count
from the next row, so circular dependencies are impossible by construction. -/
namespace Hex.Frontier
open Finset
variable {m : ℕ} {i j : Fin m} {a b : ℕ}

structure Row (m : ℕ) where
  free : ℕ
  pending : ℕ
  answer : Poly
  pivot : Fin m
  positive : ℕ
  negative : ℕ

namespace Matrix
open Poly
variable (R : Matrix m) {P X Y : Row m} {t : Bool}

def settled (P X : Row m) (t : Bool) :=
  omitMask (R.keep P.pending P.pivot t) X.pending
def stepCost (P X : Row m) (t : Bool) := pop (R.settled P X t) m

def validStep (P X : Row m) (b : Bool) : Bool :=
  decide (R.remainder P.free P.pivot b=X.free ∧
    X.pending &&& (R.keep P.pending P.pivot b)=X.pending) &&
  Table.traversal fun u : Fin m => X.free.testBit u.val=true →
    R.rangeAt u &&& R.settled P X b=0

def node (P X Y : Row m) : Bool :=
  P.free.testBit P.pivot.val && R.validStep P X true && R.validStep P Y false &&
    decide (P.answer=add (delay X.answer (R.stepCost P X true)) (delay Y.answer (R.stepCost P Y false)))

def test (P : Row m) (tail : List (Row m)) : Bool :=
  if P.free=0 then decide (P.pending=0 ∧ P.answer=[1])
  else match tail[P.positive]?, tail[P.negative]? with
    | some x,some y => R.node P x y
    | _,_ => false

def valid : List (Row m) → Bool
  | [] => true
  | p::tail => test R p tail && valid tail

def correct (P : Row m) :=
  ∀ j, spectrum R.rel (decode m P.free) (decode m P.pending) j=atD P.answer j

private theorem unpack {β : Type} {s t : Finset β} {v : β}
    (h : v ∈ @SDiff.sdiff (Finset β) (by classical exact inferInstance) s t) :
    v ∈ s ∧ v ∉ t := by
  classical
  exact mem_sdiff.mp h

theorem step_sound (h : R.legal) (w : R.validStep P X t=true) :
    freed R.rel (decode m P.free) P.pivot t=decode m X.free ∧
    Settles R.rel (freed R.rel (decode m P.free) P.pivot t)
      (available R.rel (decode m P.pending) P.pivot t) (decode m X.pending)
      (R.stepCost P X t) := by
  rw [validStep,Bool.and_eq_true,decide_eq_true_eq,Table.checked] at w
  obtain ⟨⟨a,b⟩,q⟩ := w
  rw [← R.smaller h,← R.still h,a]
  refine ⟨rfl,le_bits m b,?_,?_⟩
  · rw [stepCost,← pop_decode,settled,omit_bits]
    apply congrArg Finset.card
    ext i
    simp only [mem_sdiff]
  · intro u g v n
    have s : v ∈ decode m (R.settled P X t) := by
      rw [settled,omit_bits,mem_sdiff]
      exact unpack n
    have l := sep_bits m (q u (at_bit.mp g))
    exact not_or.mp (fun y => disjoint_left.mp l ((R.scope h).mpr y) s)

theorem node_sound (h : R.legal) (b : R.node P X Y=true)
    (x : R.correct X) (y : R.correct Y) : R.correct P := by
  simp only [node,Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨⟨⟨m,t⟩,f⟩,e⟩ := b
  obtain ⟨a,p⟩ := R.step_sound h t
  obtain ⟨g,q⟩ := R.step_sound h f
  intro j
  rw [recurrence (R.law h) (at_bit.mpr m) p q,e,at_add,at_delay,at_delay,a,g,
    show spectrum R.rel (decode _ X.free) (decode _ X.pending)=atD X.answer from funext x,
    show spectrum R.rel (decode _ Y.free) (decode _ Y.pending)=atD Y.answer from funext y]

theorem check_all (h : R.legal) {rows : List (Row m)} (g : R.valid rows=true) :
    ∀ p ∈ rows, R.correct p := by
  induction rows with
  | nil => simp
  | cons p tail ih =>
    rw [valid,Bool.and_eq_true] at g
    have f := ih g.2
    intro u y
    rcases List.mem_cons.mp y with rfl|y
    · have a := g.1
      rw [test] at a
      split at a
      next b =>
        obtain ⟨l,r⟩ := of_decide_eq_true a
        intro j
        rw [b,l,r,none_set,finish,at_one]
      next =>
        split at a
        next x y r s =>
          exact R.node_sound h a (f _ (List.mem_of_getElem? r)) (f _ (List.mem_of_getElem? s))
        next => contradiction
    exact f _ y

def certify (p : Poly) (rows : List (Row m)) :=
  match rows with
  | [] => false
  | P::_ => decide (P.free=fullMask m ∧ P.pending=fullMask m ∧ P.answer=p) && R.valid rows

theorem checked {p : Poly} {rows} (h : R.legal) (w : R.certify p rows=true) (j) :
    spectrum R.rel univ univ j=atD p j := by
  cases rows with
  | nil => contradiction
  | cons u t =>
    rw [certify,Bool.and_eq_true,decide_eq_true_eq] at w
    obtain ⟨⟨a,b,d⟩,v⟩ := w
    have x := R.check_all h v _ List.mem_cons_self j
    rwa [a,b,d,full_set] at x

end Matrix
end Hex.Frontier
