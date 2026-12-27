import Basics

/-! Packing on a cyclic list. A local certificate may list a corner more
than once far apart. No perimeter traversal theorem is needed. -/
namespace Hex.Lanes
open Finset
variable {α : Type} (hits : α → α → Bool)

/-- Read a list after two given entries, verifying the last pair as well. -/
def trail (x y : α) : List α → Bool
  | [] => true
  | z::l => hits x y && hits x z && hits y z && trail y z l

def rear (x y : α) : List α → α × α
  | [] => (x,y)
  | z::l => rear y z l

def valid [DecidableEq α] (x y : α) (l : List α) : Bool :=
  trail hits x y l && decide (rear x y l=(x,y))

def lane (a b : ℕ) : List α → List α
  | [] => []
  | z::l =>
    let c := 1-a-b
    let t := lane b c l
    if c=1 then z::t else t

variable (P : α → Bool)
def bit (x : α) : ℕ := if P x then 1 else 0

theorem walk (cap : ∀ x y, hits x y=true → bit P x+bit P y ≤ 1)
    (x y a b : α) (l : List α)
    (ok : trail hits x y l=true) (e : rear x y l=(a,b)) :
    3*(l.filter P).length+bit P x+2*bit P y ≤ l.length+bit P a+2*bit P b ∧
    (l.length+bit P a+2*bit P b ≤ 3*(l.filter P).length+bit P x+2*bit P y →
      l.filter P=lane (bit P x) (bit P y) l) := by
  induction l generalizing x y with
  | nil =>
    simp [rear] at e
    simp [e,lane]
  | cons z l ih =>
    simp only [trail,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨f,g⟩,h⟩,t⟩ := ok
    have := cap _ _ f
    have := cap _ _ g
    have := cap _ _ h
    obtain ⟨m,n⟩ := ih y z t e
    have c : ((z::l).filter P).length=bit P z+(l.filter P).length := by
      cases h : P z <;> simp [bit,h,Nat.add_comm]
    rw [c,List.length_cons]
    refine ⟨by omega,fun v => ?_⟩
    have q : 1-bit P x-bit P y=bit P z := by omega
    rw [lane,q,List.filter_cons,n (by omega)]
    cases h : P z <;> simp [bit,h]

theorem packed [DecidableEq α] (U : Finset α)
    (incompatible : ∀ x ∈ U, ∀ y ∈ U, hits x y=true → False)
    (x y : α) (l : List α) (ok : valid hits x y l=true)
    (cover : ∀ z ∈ U, z ∈ l) (tight : l.length ≤ 3*U.card) :
    l.length=3*U.card ∧ (U=(lane 0 0 l).toFinset ∨ U=(lane 0 1 l).toFinset ∨
      U=(lane 1 0 l).toFinset) := by
  let P := fun a => decide (a ∈ U)
  have cap (a b : α) (w : hits a b=true) : bit P a+bit P b ≤ 1 := by
    by_cases f : a ∈ U
    · have g : b ∉ U := fun h => incompatible a f b h w
      simp [bit,P,f,g]
    by_cases g : b ∈ U <;> simp [bit,P,f,g]
  have u : U=(l.filter P).toFinset := by
    ext a
    simp only [List.mem_toFinset,List.mem_filter,P,decide_eq_true_eq]
    exact ⟨fun h => ⟨cover a h,h⟩,And.right⟩
  have lower := List.toFinset_card_le (l:=l.filter P)
  rw [← u] at lower
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨m,n⟩ := walk hits P cap x y x y l v (of_decide_eq_true w)
  refine ⟨by omega,?_⟩
  have g := u.trans (congrArg List.toFinset (n (by omega)))
  cases l with
  | nil => simp [lane] at g ⊢;exact g
  | cons z l =>
    simp only [trail,Bool.and_eq_true] at v
    have b := cap x y v.1.1.1
    have f : bit P x=0 ∧ bit P y=0 ∨ bit P x=0 ∧ bit P y=1 ∨
        bit P x=1 ∧ bit P y=0 := by omega
    rcases f with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] at g
    · exact .inl g
    · exact .inr (.inl g)
    · exact .inr (.inr g)

end Hex.Lanes
