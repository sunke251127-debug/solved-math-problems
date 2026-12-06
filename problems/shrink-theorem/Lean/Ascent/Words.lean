import Mathlib.Data.List.Basic

namespace Ascent

def risesFrom (p : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if p < x then 1 else 0) + risesFrom x xs

def ascents : List Nat → Nat
  | [] => 0
  | x :: xs => risesFrom x xs

def cap (w : List Nat) : Nat := if w = [] then 0 else ascents w + 1

inductive AscentWord : List Nat → Prop
  | nil : AscentWord []
  | snoc {w : List Nat} {x : Nat} : AscentWord w → x ≤ cap w → AscentWord (w ++ [x])

theorem risesFrom_append_singleton (w : List Nat) (p x : Nat) :
    risesFrom p (w ++ [x]) = risesFrom p w + (if w.getLastD p < x then 1 else 0) := by
  induction w generalizing p with
  | nil => simp [risesFrom]
  | cons a t ih =>
    simp only [List.cons_append, risesFrom, ih]
    cases t <;> simp [List.getLastD, Nat.add_assoc]

theorem ascents_append_singleton (w : List Nat) (x : Nat) (hw : w ≠ []) :
    ascents (w ++ [x]) = ascents w + (if w.getLastD 0 < x then 1 else 0) := by
  cases w with
  | nil => contradiction
  | cons a t =>
    simp only [List.cons_append, ascents, risesFrom_append_singleton]
    cases t <;> simp [List.getLastD]

@[simp] theorem ascentWord_snoc_iff (w : List Nat) (x : Nat) :
    AscentWord (w ++ [x]) ↔ AscentWord w ∧ x ≤ cap w := by
  constructor
  · intro h
    generalize hm : w ++ [x] = v at h
    cases h with
    | nil => simp at hm
    | snoc h₁ h₂ =>
      obtain ⟨rfl, he⟩ := List.append_inj' hm rfl
      simp only [List.cons.injEq, and_true] at he
      subst_vars
      exact ⟨h₁, h₂⟩
  · rintro ⟨h, hx⟩
    exact .snoc h hx

end Ascent
