import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Prod

/-! Independent of the lattice. Allocate a total surplus of at most
three over one initial symbol and n subsequent symbols. -/
namespace Hex.Honey.Series
open Finset

abbrev Initial := Fin 4 × Fin 9
abbrev Letter := Fin 4 × Fin 21

inductive Word where
  | start (s : Initial)
  | put (s : Letter) (A : Word)
  deriving DecidableEq

def Word.size : Word → ℕ
  | .start _ => 0
  | .put _ W => W.size+1

def Word.weight : Word → ℕ
  | .start a => a.1.val
  | .put b W => W.weight+b.1.val

def digit (r : ℕ) : Fin 4 := ⟨r%4,Nat.mod_lt _ (by decide)⟩

theorem digit_lt {r : ℕ} (v : r ≤ 3) : (digit r).val=r := by
  exact Nat.mod_eq_of_lt (by omega)

def nextWords (r : ℕ) (S : Finset Word) : Finset Word :=
  ((univ : Finset (Fin 21)) ×ˢ S).image fun a => Word.put (digit r,a.1) a.2

def words : ℕ → ℕ → Finset Word
  | 0,r => (univ : Finset (Fin 9)).image fun i => .start (digit r,i)
  | n+1,r => (range (r+1)).biUnion fun t => nextWords (r-t) (words n t)

theorem next_card (r : ℕ) (S : Finset Word) : (nextWords r S).card=21*S.card := by
  have j : Function.Injective (fun a : Fin 21 × Word => Word.put (digit r,a.1) a.2) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ a
    simpa using a
  rw [nextWords,card_image_of_injective _ j,card_product,card_univ,Fintype.card_fin]

theorem words_card (n r : ℕ) (v : r ≤ 3) :
    (words n r).card=9*21^n*(n+r).choose n := by
  induction n generalizing r with
  | zero =>
    have j : Function.Injective (fun i : Fin 9 => Word.start (digit r,i)) := by
      intro a b e
      simpa using e
    rw [words,card_image_of_injective _ j]
    simp
  | succ n ih =>
    rw [words,card_biUnion]
    · have q : ∀ t ∈ range (r+1), (nextWords (r-t) (words n t)).card =
          (9*21^(n+1))*(t+n).choose n := by
        intro t h
        have z := mem_range.mp h
        rw [next_card,ih _ (by omega),add_comm t n,pow_succ]
        ac_rfl
      rw [sum_congr rfl q,← mul_sum,Nat.sum_range_add_choose]
      rw [show r+n+1=n.succ+r by omega]
    intro i a j b ne
    apply disjoint_left.mpr
    intro V x y
    obtain ⟨p,_,rfl⟩ := mem_image.mp x
    obtain ⟨q,_,e⟩ := mem_image.mp y
    have z := congrArg (fun s : Letter => s.1.val) (Word.put.inj e).1
    change (digit (r-j)).val=(digit (r-i)).val at z
    rw [digit_lt (by omega),digit_lt (by omega)] at z
    have := mem_range.mp a
    have := mem_range.mp b
    omega

theorem words_spec {n r : ℕ} {W : Word} (v : r ≤ 3) (m : W ∈ words n r) :
    W.size=n ∧ W.weight=r := by
  induction n generalizing r W with
  | zero =>
    rw [words] at m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact ⟨rfl,digit_lt v⟩
  | succ n ih =>
    rw [words] at m
    obtain ⟨t,b,e⟩ := mem_biUnion.mp m
    obtain ⟨⟨j,U⟩,h,rfl⟩ := mem_image.mp e
    have y := mem_range.mp b
    obtain ⟨f,g⟩ := ih (by omega : t ≤ 3) (mem_product.mp h).2
    change U.size+1=n+1 ∧ U.weight+(digit (r-t)).val=r
    rw [f,g,digit_lt (by omega)]
    omega

end Hex.Honey.Series
