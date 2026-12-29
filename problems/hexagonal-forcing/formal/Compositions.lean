import PulseLetters
import Mathlib.Data.Nat.Choose.Sum

/-! Weak compositions indexed by the actual number of entries. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

def words : ℕ → ℕ → Finset (List ℕ)
  | 0, r => if r=0 then {[]} else ∅
  | m+1, r => (range (r+1)).biUnion fun a => (words m (r-a)).image (List.cons a)

theorem words_iff : W ∈ words m r ↔ W.length=m ∧ W.sum=r := by
  induction m generalizing W r with
  | zero =>
    cases W <;> by_cases e : r=0 <;> simp [words,e,eq_comm]
  | succ m ih =>
    cases W with
    | nil => simp [words]
    | cons b L =>
      simp only [words,mem_biUnion,mem_image,ih,List.cons.injEq,List.length_cons,List.sum_cons,
        Nat.succ.injEq,mem_range]
      constructor
      · rintro ⟨d,x,W,⟨l,v⟩,rfl,rfl⟩
        exact ⟨l,by omega⟩
      rintro ⟨l,h⟩
      exact ⟨b,by omega,L,⟨l,by omega⟩,rfl,rfl⟩

theorem reverse_words (x : W ∈ words m r) : W.reverse ∈ words m r := by
  simpa only [words_iff,List.length_reverse,List.sum_reverse] using x

theorem one_word (r : ℕ) : words 1 r={[r]} := by
  ext W
  rw [words_iff,mem_singleton]
  cases W with
  | nil => simp
  | cons a L =>
    cases L <;> simp

theorem words_disjoint (m r : ℕ) :
    (↑(range (r+1)) : Set ℕ).PairwiseDisjoint
      (fun a => (words m (r-a)).image (List.cons a)) := by
  intro i _ j _ g
  refine disjoint_left.mpr ?_
  intro W x y
  obtain ⟨P,_,rfl⟩ := mem_image.mp x
  obtain ⟨Q,_,e⟩ := mem_image.mp y
  exact g (List.cons.inj e).1.symm

theorem words_size_left (n r : ℕ) : (words (n+1) r).card=(r+n).choose n := by
  induction n generalizing r with
  | zero => simp [one_word]
  | succ n ih =>
    rw [words,card_biUnion (words_disjoint _ _)]
    have e (a : ℕ) : ((words (n+1) (r-a)).image (List.cons a)).card=(r-a+n).choose n := by
      rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),ih]
    simp only [e]
    have w := sum_range_reflect (fun a => (a+n).choose n) (r+1)
    rw [Nat.add_sub_cancel] at w
    rw [w,Nat.sum_range_add_choose,add_assoc]

theorem words_size (n r : ℕ) : (words (n+1) r).card=(n+r).choose r := by
  rw [words_size_left,add_comm r n,← Nat.choose_symm (show r≤n+r by omega),Nat.add_sub_cancel]

end Hex.Honey.Radial