import ArcQuot

/-! Each outside vertex supplies a row of a ternary array.
There is also a common base row. Certificates for the rows are
preserved by fixing a column with at most two exceptional rows. -/
namespace Screening.Layers

inductive Seat
  | left | middle | right
  deriving DecidableEq

end Screening.Layers

namespace Screening.Layers
open Finset
variable {ι σ : Type}
  {V : Finset ι} {E F : Finset σ} {f g : σ → ι} {x y z : ι} {e d : σ}
variable {A U : Finset σ} {Z : σ → ι → Seat} {B : ι → Seat} {i j k : ι}
open Seat

def changes (A : Finset σ) (B : ι → Seat) (Z : σ → ι → Seat) (i : ι) :=
  A.filter fun e => Z e i ≠ B i

def Solo (A : Finset σ) (B : ι → Seat) (Z : σ → ι → Seat) (e : σ) (i : ι) :=
  Z e i ≠ B i ∧ ∀ d ∈ A, d ≠ e → Z d i ≠ Z e i

def Pass (w : ι → Seat) (i j : ι) := w i = left ∨ w j = right

structure PairRow (A : Finset σ) (B : ι → Seat) (Z : σ → ι → Seat)
    (e : σ) (i j : ι) : Prop where
  diff : i ≠ j
  src : Z e i ≠ left
  dst : Z e j ≠ right
  base : Pass B i j
  other : ∀ d ∈ A, d ≠ e → Pass (Z d) i j

def Valid (V : Finset ι) (A : Finset σ) (B : ι → Seat) (Z : σ → ι → Seat) :=
  ∀ e ∈ A, (∃ i ∈ V, Solo A B Z e i) ∨
    (∃ i ∈ V, ∃ j ∈ V, PairRow A B Z e i j) ∨
    (∃ i ∈ V, Z e i ≠ B i ∧ (changes A B Z i).card ≤ 2)

theorem Valid.reduce [DecidableEq ι] [DecidableEq σ]
    (h : Valid V A B Z) (i : ι) :
    Valid (V.erase i) (A \ changes A B Z i) B Z := by
  let D := A \ changes A B Z i
  have sub : D ⊆ A := sdiff_subset
  have fix (d) (m : d ∈ D) : Z d i = B i := by
    by_contra n
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨sub m,n⟩)
  intro e he
  rcases h e (sub he) with ⟨j,hj,u,v⟩|⟨j,hj,k,hk,p⟩|⟨j,hj,n,b⟩
  · exact .inl ⟨j,mem_erase.mpr ⟨fun eq => u (eq.symm ▸ fix e he),hj⟩,u,
      fun d m ne => v d (sub m) ne⟩
  · by_cases a : j = i
    · subst j
      have l : B i ≠ left := (fix e he) ▸ p.src
      have r := p.base.resolve_left l
      refine .inl ⟨k,mem_erase.mpr ⟨Ne.symm p.diff,hk⟩,?_,?_⟩
      · exact fun eq => p.dst (eq.trans r)
      intro d m ne eq
      have u := (p.other d (sub m) ne).resolve_left (fun q => l ((fix d m).symm.trans q))
      exact p.dst (eq.symm.trans u)
    by_cases b : k = i
    · subst k
      have r : B i ≠ right := (fix e he) ▸ p.dst
      have l := p.base.resolve_right r
      refine .inl ⟨j,mem_erase.mpr ⟨a,hj⟩,?_,?_⟩
      · exact fun eq => p.src (eq.trans l)
      intro d m ne eq
      have u := (p.other d (sub m) ne).resolve_right (fun q => r ((fix d m).symm.trans q))
      exact p.src (eq.symm.trans u)
    exact .inr (.inl ⟨j,mem_erase.mpr ⟨a,hj⟩,k,mem_erase.mpr ⟨b,hk⟩,
      p.diff,p.src,p.dst,p.base,fun d m ne => p.other d (sub m) ne⟩)
  refine .inr (.inr ⟨j,mem_erase.mpr ⟨fun eq => n (eq.symm ▸ fix e he),hj⟩,n,?_⟩)
  apply le_trans _ b
  apply card_le_card
  intro d m
  exact mem_filter.mpr ⟨sub (mem_filter.mp m).1,(mem_filter.mp m).2⟩

theorem Seat.three (a b c d : Seat) (ab : b ≠ a) (ac : c ≠ a)
    (bc : b ≠ c) (db : d ≠ b) (dc : d ≠ c) : d = a := by
  revert ab ac bc db dc
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem Solo.single [DecidableEq σ] (he : e ∈ A) (p : Solo A B Z e i) (q : Solo A B Z d i)
    (big : 2 < (changes A B Z i).card) : e = d := by
  by_contra n
  have sub : changes A B Z i ⊆ {e,d} := by
    intro t m
    obtain ⟨u,v⟩ := mem_filter.mp m
    by_contra b
    simp only [mem_insert,mem_singleton,not_or] at b
    exact v (Seat.three _ _ _ _ p.1 q.1 (q.2 e he n) (p.2 t u b.1) (q.2 t u b.2))
  have t := (card_le_card sub).trans (card_insert_le e {d})
  rw [card_singleton] at t
  omega

end Screening.Layers
