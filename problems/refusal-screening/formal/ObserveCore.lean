import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card

/-! Lower bound for adaptive, two-colour homogeneous tests on a balanced
population. The source variables F have fixed weight. Those in P are free.
A pair of opposite colours is represented by one free bit and its complement. -/
namespace Screening.Observation
open Finset

variable {ι V : Type} [DecidableEq ι]

def mass (F : Finset ι) (x : ι → Bool) : ℕ := (F.filter fun i => x i).card

def balanced (F : Finset ι) (k : ℕ) : Prop :=
  2*k ≤ F.card+1 ∧ F.card ≤ 2*k+1

def price (F P : Finset ι) : ℕ := F.card-1+P.card

def put (x : ι → Bool) (a : ι) (b : Bool) := fun i => if i=a then b else x i

def legal (F P : Finset ι) (f : (ι → Bool) → Bool) : Prop :=
  (∃ c : Bool, ∀ x, f x = c) ∨
  (∃ a ∈ P, ∀ x, f x=x a) ∨
  (∃ a ∈ P, ∀ x, f x= !(x a)) ∨
  (∃ a ∈ F, ∀ x, f x=x a)

def allLegal (F P : Finset ι) (e : (ι → Bool) → V → Bool) :=
  ∀ i, legal F P (fun x => e x i)

def asks (S : Finset V) (c : Bool) (b : V → Bool) : Prop :=
  ∀ i ∈ S, b i = c

inductive Query (V : Type)
  | leaf
  | node (S : Finset V) (c : Bool) (yes no : Query V)

def depth : Query V → ℕ
  | .leaf => 0
  | .node _ _ l r => max (depth l) (depth r) + 1

def same : Query V → (V → Bool) → (V → Bool) → Prop
  | .leaf, _, _ => True
  | .node S c l r, x, y =>
      (asks S c x ∧ asks S c y ∧ same l x y) ∨
      (¬asks S c x ∧ ¬asks S c y ∧ same r x y)

def solves (q : Query V) (F P : Finset ι) (k : ℕ) (e : (ι → Bool) → V → Bool) :=
  ∀ x y, mass F x=k → mass F y=k → same q (e x) (e y) →
    ∀ i ∈ F ∪ P, x i = y i

omit [DecidableEq ι] in
theorem balanced_range {F : Finset ι} {k : ℕ} (h : balanced F k) : k ≤ F.card := by
  unfold balanced at h
  omega

theorem mass_witness {F : Finset ι} {k : ℕ} (h : k ≤ F.card) :
    ∃ x : ι → Bool, mass F x=k := by
  obtain ⟨U,u,r⟩ := exists_subset_card_eq h
  refine ⟨fun i => decide (i ∈ U),?_⟩
  have a : F.filter (fun i => decide (i ∈ U) = true) = U := by
    ext i
    simp only [mem_filter,decide_eq_true_eq]
    exact ⟨fun p => p.2,fun p => ⟨u p,p⟩⟩
  unfold mass
  rw [a,r]

omit [DecidableEq ι] in
theorem mass_more {F : Finset ι} {x y : ι → Bool}
    (eq : ∀ i ∈ F, x i = y i) : mass F x = mass F y := by
  unfold mass
  exact congrArg card (filter_congr fun i hi => by rw [eq i hi])

theorem mass_drop {F : Finset ι} {a : ι} (h : a ∈ F) (x : ι → Bool) :
    mass F x = mass (F.erase a) x + (if x a then 1 else 0) := by
  have e : F = insert a (F.erase a) := (insert_erase h).symm
  conv => lhs; rw [e]
  unfold mass
  rw [filter_insert]
  split <;> simp

end Screening.Observation
