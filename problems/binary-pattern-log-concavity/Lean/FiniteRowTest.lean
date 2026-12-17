import Patterns

/-! A fixed row can skip both limiting candidates. Exercise the whole
chain using concrete split lengths, together with nonadjacent comparisons. -/

open Patterns.Weighted
open Patterns.Weighted.FiniteRow
open Patterns.Weighted.Down

noncomputable section

private def sample (x y : Bool) (i j : ℕ) (h : i+j=1) : Family :=
  ⟨x,y,i,j,by omega,1/1000,by norm_num,by norm_num⟩

private def original := sample true false 0 1 (by decide)
private def direction2 := sample false true 1 0 (by decide)
private def direction3 := sample false false 1 0 (by decide)
private def direction4 := sample true true 0 1 (by decide)

example : Winner original 100 48 56 := jump_up10 original rfl rfl rfl rfl
example : Winner direction2 100 48 56 := jump_down01 direction2 rfl rfl rfl rfl
example : Winner direction3 100 48 57 := jump_up01 direction3 rfl rfl rfl rfl
example : Winner direction4 100 48 56 := jump_down10 direction4 rfl rfl rfl rfl

example :
    original.gap false 100 56 < min (original.gap false 100 48) (original.gap false 100 49) := by
  have hw := jump_up10 original rfl rfl rfl rfl
  have h (k : ℕ) (hk : k=48 ∨ k=49) : 0 < original.words 100 k := by
    rw [original.weighted_three_support rfl 100 k (by decide) (by omega)]
    rcases hk with rfl|rfl <;>
      norm_num [original,sample,Family.model,Family.index,Family.offset]
  exact lt_min (hw.2.2 48 le_rfl (h _ (Or.inl rfl)) (by decide))
    (hw.2.2 49 (by decide) (h _ (Or.inr rfl)) (by decide))
