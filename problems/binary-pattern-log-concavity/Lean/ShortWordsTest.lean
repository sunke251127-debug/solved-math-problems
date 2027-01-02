import Patterns.FiniteAxisFifteen

/-!
Boundary examples for the kernel checker and the shortest failure.
-/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.FiniteAxis

example : ¬boundedFailure 1 2 7 (10^30) :=
  IntPoly.seven le_rfl (by decide) (by norm_num)

example : ¬boundedFailure 1 2 8 (13153526317580972003/10^18) := by
  rw [eight_iff le_rfl (by decide) (by norm_num)]
  norm_num [quintic]

example : boundedFailure 1 3 8 (13153526317580972004/10^18) := by
  rw [eight_iff le_rfl (by decide) (by norm_num)]
  norm_num [quintic]

-- The same explicit witness as the sample run in the guide.
example : fails 1 2 eight (109/8) :=
  eight_fails (Or.inl rfl) (by norm_num) (by norm_num [quintic])

example : ¬boundedFailure 2 2 8 100 := by
  rw [eight_iff (by decide) (by decide) (by norm_num)]
  norm_num

-- At equality the first possible obstruction still passes.
example {t : ℝ} (ht : 0 < t) (he : quintic t = 0) :
    ¬boundedFailure 1 3 8 t := by
  rw [eight_iff le_rfl (by decide) ht.le,he]
  simp

example : Cleared 15 15 := cleared_fifteen le_rfl le_rfl

example (P K N : ℕ) (hp : 1 ≤ P) (hk : 1 ≤ K) (hn : 15 ≤ N) (U : ℝ) :
    marks P K 15 N U = ∅ :=
  no_marks hp hk le_rfl hn U

example {c : Center} (hn : c.n ≤ 15) (hf : fails 1 2 c 14) :
    fails 1 2 c (10^30) :=
  irreversible le_rfl (by decide) hn (by norm_num) (by norm_num) hf
