import Patterns

/-! Independent tests using only the aggregate import. -/

open Patterns.Nested Filter Topology
noncomputable section

-- The second extra threshold skips a length.
private def left : Chain where
  a i := 2*i+1
  b _ := 0
  ha := fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1
  hb := fun _ _ _ => le_rfl
  hp := by decide

private def right : Chain where
  a _ := 0
  b i := 2*i+1
  ha := fun _ _ _ => le_rfl
  hb := fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1
  hp := by decide

example (l n : ℕ) (f : ℕ → ℕ → ℝ) :
    left.joint true false l f n = right.joint true false l f n :=
  left.joint_congr right _ _ _ (fun i _ => by simp [Chain.width, left, right]) n f

-- In 0001 the two extra factors 001 and 0001 both contribute.
example (z : ℝ) : staircase.count false false 2 z 4 3 = z^2 := by
  norm_num [Chain.count, Chain.joint, Chain.extra, Chain.factor, staircase,
    Patterns.Weighted.sumWords, Patterns.Weighted.mark, Patterns.Weighted.block,
    Patterns.TwoRun.occurrences, List.replicate_succ, List.isPrefixOf]

example (n k : ℕ) (hn : 1 ≤ n) (z : ℝ) (hz : 0 < z) :
    0 < staircase.count false true 4 z n k ↔ 6*k + 4 ≤ 5*n :=
  staircase.count_pos_iff _ _ _ (fun _ _ => rfl) z hz n k hn

example : staircase.gap true false 2 1 false 29 2 = 500025/528529 := by
  simpa [sample] using staircase.triple_value true false (fun _ _ => rfl)

example : ∃ n k, 1 ≤ n ∧ 1 ≤ k ∧ 0 < staircase.count true true 1 1 n k ∧
    staircase.gap true true 1 1 true n k < 1 :=
  staircase.small_failure true true 1 (Or.inl rfl) (fun _ _ => rfl)

example : sInf {x : ℝ | ∃ n k, 1 ≤ n ∧ 1 ≤ k ∧ 0 < staircase.count true false 0 1 n k ∧
    x = staircase.gap true false 0 1 false n k} = 7/5 := by
  rw [staircase.plain_sInf _ _ _ _ (by decide)]
  norm_num [plainBound]

example (z : ℝ) (l : ℕ) :
    Tendsto (fun n => left.gap false true (l+2) z false n 1) atTop (𝓝 (3/2)) := by
  convert left.gap_tendsto false true l z false 1 (by decide) using 2
  norm_num [Chain.column, Chain.cutoff, Chain.shift, Chain.width, left]

example (z : ℝ) (l : ℕ) :
    Tendsto (fun n => left.gap true true (l+2) z false n 4) atTop (𝓝 (5/6)) := by
  convert left.gap_tendsto true true l z false 4 (by decide) using 2
  norm_num [Chain.column, Chain.cutoff, Chain.shift]

example (p : Chain) (K : ℕ) (hK : 1 ≤ K) (N : ℕ) (x : ℝ) (hx : 1 < x) :
    ∃ n k, N ≤ n ∧ K ≤ k ∧ 0 < p.count true false 3 1 n k ∧
      p.gap true false 3 1 false n k < x := by
  have hv : Chain.cutoff true false false K < x := by
    simpa [Chain.cutoff, Chain.shift, div_self (show (K : ℝ)+1 ≠ 0 by positivity)] using hx
  obtain ⟨n,k,_,hn,hk,_,hp,_,hg⟩ :=
    p.larger_fails true false 1 1 false K hK x hv N
  exact ⟨n,k,hn,by omega,hp,hg⟩
