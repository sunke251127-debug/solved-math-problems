import Patterns

/-! Independent tests using only the aggregate import. -/

noncomputable section
open Patterns Patterns.Conv

-- The indicator tests one polynomial coefficient, including the even
-- correction at m=2i. No shift needs to be integral.
example {s t c : ℝ} {a b : ℕ → ℝ} (p : Bound s c a) (q : Bound t c b)
    (n m : ℕ) :
    ((n:ℝ)+s+t+1-c) *
      (∑ i ∈ Finset.range (n+1), defect s c a i * defect t c b (n-i) *
        (if 2*i = m then 1 else 0)) ≤
    slack s t c (paired a) (paired b) (fun d => if d = m then 1 else 0) n :=
  p.defect_test q (fun d => if d = m then 1 else 0) (by intro i; dsimp only; split <;> simp) n

example {s t c : ℝ} {a b : ℕ → ℝ} (p : Bound s c a) (q : Bound t c b)
    (hc : 0 < c) (hc1 : c < 1) (ha : Diverse a) (hb : Diverse b)
    {k : ℕ} (hk : 0 < k) (hp : 0 < convolve a b k) :
    c < gap (s+t) (convolve a b) k := (p.strict_of_diverse q hc hc1 ha hb).gap_gt hk hp

-- For 5 and 6 letters the sum counts at total score three change if
-- scores below one are deleted separately before adding the words.
example : tuples 0 [5,6] 3 = 200 ∧ tuples 1 [5,6] 1 = 194 := by decide +kernel
example : tuples 0 [3,4] 0 = 4 ∧ tuples 0 [3,4] 1 = 14 ∧ tuples 0 [3,4] 2 = 12 ∧
    tuples 0 [3,4] 3 = 2 := by decide +kernel

example (m : ℕ) :
    sInf {x : ℝ | ∃ ns : List ℕ, ∃ k : ℕ, ns.length = m+1 ∧ (∀ n ∈ ns, 1 ≤ n) ∧
      1 ≤ k ∧ 0 < tuples 0 ns k ∧ x = tupleGap 0 ns k} = 8/9 :=
  fixed_tuple_sInf m

example :
    sInf {x : ℝ | ∃ ns : List ℕ, ∃ k : ℕ, (∀ n ∈ ns, 1 ≤ n) ∧ 1 ≤ k ∧
      0 < tuples 1 ns k ∧ x = tupleGap 1 ns k} = 61/64 := by
  rw [tuple_gap_sInf]
  change 1 - (3:ℕ) / (Nat.fib 6:ℝ)^2 = (61:ℝ)/64
  rw [show Nat.fib 6 = 8 by decide]
  norm_num

example : tupleGap 0 [400,400,400] 4 < (436:ℝ)/441 := by
  have hc : cutoffConstant 4 = (436:ℝ)/441 := by
    change 1 - (5:ℕ)/(Nat.fib 8:ℝ)^2 = (436:ℝ)/441
    rw [show Nat.fib 8 = 21 by decide]
    norm_num
  exact three_below_cutoff.2.trans_eq hc

-- Mix 10,011 with 01,100 and use two independent positive tilts.
private def component (v u : Bool) (m : ℕ) (x : ℝ) (hx : 0 < x) : Component :=
  ⟨⟨⟨v, u, 0, 1, by decide, 1, by norm_num, by norm_num⟩, rfl, rfl⟩,
    m+1, by omega, 0, x, hx, false⟩

example (m n : ℕ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Controlled (7/9) (batch ([component true false m x hx, component false true n y hy].map
      Component.input)) := by
  apply Component.combine (by norm_num) (by norm_num)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl <;>
    norm_num [Component.best, component, Weighted.Family.best, Weighted.cutoff, Weighted.column,
      Weighted.scale, Weighted.gamma, Weighted.mass, Weighted.det,
      Weighted.Family.correction, Weighted.Family.model, min_def]
