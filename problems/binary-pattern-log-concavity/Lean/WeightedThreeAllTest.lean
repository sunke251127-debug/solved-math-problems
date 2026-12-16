import Patterns

/-! Literal weights, both scales, zero hit weight and the finite transition. -/
open Patterns.Weighted
open Patterns.Weighted.Family

noncomputable section

private def pair (b u : Bool) (z : ℝ) (h : 0 ≤ z) (h' : z ≤ 1) : Family :=
  ⟨b, u, 0, 1, by decide, z, h, h'⟩

private def q (b u : Bool) := pair b u (2/3) (by norm_num) (by norm_num)

example : (q true false).best false 1 = 7/8 := by
  rw [weighted_three_best _ (by decide)]
  norm_num [q,pair,threeConstant]

example : (q false true).best false 1 = 3/4 := by
  rw [weighted_three_best _ (by decide)]
  norm_num [q,pair,threeConstant]

example : (q false false).best false 1 = 1/3 := by
  rw [weighted_three_best _ (by decide)]
  norm_num [q,pair,threeConstant]

example :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ 0 < (q true true).words n k ∧
      x = (q true true).gap false n k} = -2/9 := by
  rw [weighted_three_sInf _ (by decide) _ _ le_rfl,weighted_three_best _ (by decide)]
  norm_num [q,pair,threeConstant]

example (x : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < (q true true).words n k →
      x < (q true true).gap true n k) ↔ x ≤ -1/3 := by
  rw [weighted_three_uniform_iff _ (by decide) _ _ le_rfl]
  norm_num [best,cutoff,column,scale,gamma,mass,det,correction,model,q,pair,min_def]

example (b u : Bool) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hu : 0 < (pair b u (1/2) (by norm_num) (by norm_num)).words n k) :
    let w := pair b u (1/2) (by norm_num) (by norm_num)
    w.words n (k-1)*w.words n (k+1) < w.words n k^2 := by
  apply (weighted_three_all_lengths_iff _ (by rfl)).mpr _ n k hn hk hu
  intro _ _
  exact le_rfl

private def avoid := pair true false 0 (by norm_num) (by norm_num)

example (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    0 < avoid.words n k ↔ 2*k+1 ≤ n := by
  rw [weighted_three_support _ (by decide) _ _ hn hk]
  simp [avoid,pair,model]
  omega

example : firstViolation (67/72) = 10 := by
  have h : ⌊lengthScale (67/72)⌋₊ = 8 :=
    (Nat.floor_eq_iff' (by decide)).mpr (by norm_num [lengthScale])
  norm_num [firstViolation,h,criticalWeight]

example : firstViolation (501/1000) = 3003 := by
  norm_num [firstViolation,lengthScale,criticalWeight]

private def tie := pair true true (67/72) (by norm_num) (by norm_num)

example : tie.firstMinor 9 = 0 :=
  ((weighted_three_first_sign tie (by decide) rfl rfl 9 (by decide)).2.1).mpr
    (by norm_num [tie,pair,criticalWeight])

private def unitDown := pair true true 1 (by norm_num) (by norm_num)

example (n : ℕ) (hn : 1 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → unitDown.words n (k-1)*unitDown.words n (k+1) ≤
      unitDown.words n k^2) ↔ n < 9 := by
  rw [weighted_three_row_iff _ (by decide) n hn]
  norm_num [unitDown,pair,firstViolation,lengthScale,criticalWeight]

example : unitDown.firstMinor 8 = 1 := by
  rw [weighted_three_first_minor _ (by decide) rfl rfl 8 (by decide)]
  norm_num [unitDown,pair,criticalWeight]

example : unitDown.firstMinor 9 = -35 := by
  rw [weighted_three_first_minor _ (by decide) rfl rfl 9 (by decide)]
  norm_num [unitDown,pair,criticalWeight]

open Patterns.Conv

private def mixA : ScoredWord :=
  ⟨q true false, by decide, 11, by decide, 0, 2, by norm_num, false⟩

private def mixB : ScoredWord :=
  ⟨avoid, by decide, 12, by decide, 0, 1/2, by norm_num, true⟩

-- Independent tilts, weights 2/3 and 0. The common constant is 7/8.
example (k : ℕ) (hk : 1 ≤ k)
    (hp : 0 < (batch [mixA.input,mixB.input]).values k) :
    7/8 < Patterns.Conv.gap 0 (batch [mixA.input,mixB.input]).values k := by
  have h : ∀ x ∈ [mixA,mixB], (7:ℝ)/8 ≤ x.best := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;>
      norm_num [ScoredWord.best,mixA,mixB,q,avoid,pair,Family.best,cutoff,
        column,scale,gamma,Patterns.Weighted.mass,Patterns.Weighted.det,correction,model,min_def]
  have hG := ScoredWord.gap_gt (by norm_num) (by norm_num) h hk hp
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    show mixA.shift=0 by rfl,show mixB.shift=0 by
      norm_num [ScoredWord.shift,mixB,avoid,pair,model],
    show mixA.d=0 by rfl,show mixB.d=0 by rfl,Nat.cast_zero,add_zero] using hG
