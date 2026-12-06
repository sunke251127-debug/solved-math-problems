import Ascent.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Ascent

/-- Distinct subsequences of a fixed length. -/
def subs (k : Nat) (w : List Nat) := (List.sublistsLen k w).toFinset

theorem mem_subs {k : Nat} {p w : List Nat} :
    p ∈ subs k w ↔ p.Sublist w ∧ p.length = k := by
  simp [subs]

theorem subs_snoc (k : Nat) (w : List Nat) (x : Nat) :
    subs (k+1) (w ++ [x]) =
      subs (k+1) w ∪ (subs k w).image (fun p => p ++ [x]) := by
  ext p
  induction p using List.reverseRecOn with
  | nil => simp [mem_subs]
  | append_singleton u a _ =>
    simp only [Finset.mem_union, Finset.mem_image, mem_subs, sublist_snoc_iff,
      List.length_append, List.length_singleton, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h, hl⟩
      rcases h with h | ⟨rfl,h⟩
      · exact Or.inl ⟨h,hl⟩
      · exact Or.inr ⟨u,⟨h,hl⟩,rfl⟩
    · rintro (⟨h,hl⟩ | ⟨v,⟨h,hl⟩,he⟩)
      · exact ⟨Or.inl h,hl⟩
      · have huv := List.append_inj_left' he rfl
        have hax : a = x := by simpa using congrArg (fun l : List Nat => l.getLastD 0) he.symm
        subst u
        exact ⟨Or.inr ⟨hax,h⟩,hl⟩

/-- A prefix summary. The actual prefix and its length are not stored. -/
structure Memory where
  last : Option Nat
  bound : Nat
  one : Finset (List Nat)
  two : Finset (List Nat)
  three : Finset (List Nat)
  deriving DecidableEq

def encode (w : List Nat) : Memory :=
  ⟨w.getLast?, cap w, subs 1 w, subs 2 w, subs 3 w⟩

def Memory.choices (m : Memory) :=
  Finset.range (m.bound + 1) \ m.three.biUnion endpoints

def Memory.advance (m : Memory) (x : Nat) : Memory :=
  ⟨some x, match m.last with
    | none => 1
    | some p => m.bound + (if p < x then 1 else 0),
   insert [x] m.one, m.two ∪ m.one.image (fun p => p ++ [x]),
   m.three ∪ m.two.image (fun p => p ++ [x])⟩

@[simp] theorem encode_choices (w : List Nat) : (encode w).choices = choices w := rfl

theorem encode_snoc (w : List Nat) (x : Nat) :
    encode (w ++ [x]) = (encode w).advance x := by
  have h₁ : subs 0 w = {[]} := by simp [subs, List.sublistsLen_zero]
  have hcap : cap (w ++ [x]) = (match w.getLast? with
      | none => 1 | some p => cap w + (if p < x then 1 else 0)) := by
    cases w with
    | nil => simp [cap, ascents, risesFrom]
    | cons a t =>
      rw [cap, if_neg (by simp), ascents_append_singleton _ _ (by simp)]
      simp [cap, List.getLastD, List.getLast?_eq_some_getLast, Nat.add_right_comm]
  simp only [encode, Memory.advance, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, hcap]
  rw [subs_snoc 2, subs_snoc 1, subs_snoc 0, h₁]
  simp

def continuations : Nat → Memory → Nat
  | 0, _ => 1
  | k+1, m => ∑ x ∈ m.choices, continuations k (m.advance x)

theorem sum_words_succ (n : Nat) (f : List Nat → Nat) :
    ∑ w ∈ words (n+1), f w = ∑ w ∈ words n, ∑ x ∈ choices w, f (w ++ [x]) := by
  rw [words, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro w hw
    apply Finset.sum_image
    intro a _ b _ he
    simpa using he
  · intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp h₂
    exact huv (List.append_inj_left' he rfl).symm

theorem A_split (n k : Nat) :
    A (n+k) = ∑ w ∈ words n, continuations k (encode w) := by
  induction k generalizing n with
  | zero => simp [A, continuations]
  | succ k ih =>
    calc
      A (n+(k+1)) = A ((n+1)+k) := by congr 1; omega
      _ = _ := ih (n+1)
      _ = _ := by rw [sum_words_succ]; simp [continuations, encode_snoc]

/-- All lengths, counted from the original four-position avoidance predicate. -/
theorem exact_count (n : Nat) : A n = continuations n (encode []) := by
  simpa [words] using A_split 0 n

end Ascent
