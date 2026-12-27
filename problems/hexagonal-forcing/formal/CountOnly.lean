import FrontDAG

/-! Count upward closed subsets on several induced suborders at once.
A row points only to later rows. Different initial masks can use
the same previously proved subproblem. -/
namespace Hex.Frontier
open Finset
set_option autoImplicit false

section
open scoped Classical
variable {β : Type} {r : β → β → Prop} {A : Finset β} {x : β}

theorem count_side (o : OrderLaw r) (p : x ∈ A) (b : Bool) :
    ((choices r A).filter fun I => x ∈ I ↔ b=true).card=(choices r (freed r A x b)).card := by
  have eq : (choices r A).filter (fun I => x ∈ I ↔ b=true)=
      (choices r (freed r A x b)).image (fill r A x b) := by
    ext I
    rw [mem_filter,in_choices,mem_image]
    constructor
    · rintro ⟨g,u⟩
      exact ⟨_,in_choices.mpr (restrict_ok g x b),fill_restrict g p u⟩
    rintro ⟨J,e,rfl⟩
    have g := in_choices.mp e
    exact ⟨fill_ok o g,fill_contains o p g⟩
  rw [eq]
  apply card_image_iff.mpr
  intro I c J d w
  exact (restrict_fill (in_choices.mp c)).symm.trans
    ((congrArg (· ∩ freed r A x b) w).trans (restrict_fill (in_choices.mp d)))

theorem count_both (o : OrderLaw r) (p : x ∈ A) :
    (choices r A).card=(choices r (freed r A x true)).card+
      (choices r (freed r A x false)).card := by
  rw [← count_side o p,← count_side o p]
  simp only [iff_true,Bool.false_eq_true,iff_false]
  exact (card_filter_add_card_filter_not (s:=choices r A) (fun I => x ∈ I)).symm

end

structure CountRow (m : ℕ) where
  free : ℕ
  total : ℕ
  pivot : Fin m
  yes : ℕ
  no : ℕ

namespace Matrix
variable {m : ℕ} (R : Matrix m) {P X Y : CountRow m} {L : List (CountRow m)}

def countStep (P : CountRow m) (L : List (CountRow m)) : Bool :=
  if P.free=0 then decide (P.total=1)
  else match L[P.yes]?,L[P.no]? with
  | some x,some y => P.free.testBit P.pivot.val &&
      decide (R.remainder P.free P.pivot true=x.free ∧
        R.remainder P.free P.pivot false=y.free ∧ P.total=x.total+y.total)
  | _,_ => false

def countTest : List (CountRow m) → Bool
  | [] => true
  | P::L => R.countStep P L && countTest L

theorem count_sound (a : R.legal) (s : R.countTest L=true) :
    ∀ p ∈ L, (choices R.rel (decode m p.free)).card=p.total := by
  induction L with
  | nil => simp
  | cons P L ih =>
    rw [countTest,Bool.and_eq_true] at s
    have z := ih s.2
    intro p b
    rcases List.mem_cons.mp b with rfl|v
    · have g := s.1
      rw [countStep] at g
      split at g
      next h =>
        have e : choices R.rel ∅={∅} := by ext I;simp [in_choices,Closed]
        rw [h,none_set,e,card_singleton,of_decide_eq_true g]
      next =>
        split at g
        next x y u v =>
          rw [Bool.and_eq_true,decide_eq_true_eq] at g
          obtain ⟨h,d,e,f⟩ := g
          rw [count_both (R.law a) (at_bit.mpr h),← R.smaller a,← R.smaller a,d,e,
            z _ (List.mem_of_getElem? u),z _ (List.mem_of_getElem? v),f]
        next => contradiction
    exact z _ v

def lookupMass (L : List (CountRow m)) (mask : ℕ) : ℕ :=
  ((L.find? fun x => x.free == mask).map CountRow.total).getD 0

theorem mass_le (a : R.legal) (s : R.countTest L=true) (mask : ℕ) :
    lookupMass L mask ≤ (choices R.rel (decode m mask)).card := by
  rw [lookupMass]
  cases h : L.find? (fun x => x.free == mask) with
  | none => exact Nat.zero_le _
  | some p =>
    have b := List.find?_some h
    have e : p.free=mask := beq_iff_eq.mp b
    rw [← e,R.count_sound a s p (List.mem_of_find?_eq_some h)]
    exact le_rfl

end Matrix
end Hex.Frontier
