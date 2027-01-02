import Patterns.RayGlobal
import Patterns.RayDetect

/-!
The equality case j = P, a bounded cap, and two independent questions
on the entire axis (the optimal value and validity).
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter Set

variable {P K J : ℕ}

example :
    let c := Ray.target 1 1 le_rfl le_rfl
    (Ray.compactGap c).step.val 0 0 = 0 ∧
      (Ray.compactGap c).step.step.val 0 0 = 8/3 := by
  let c := Ray.target 1 1 le_rfl le_rfl
  have ho : c.k%2 = 1 := rfl
  have he : c.k = c.p := rfl
  have hk : c.k = 1 := rfl
  have hp : c.p = 1 := rfl
  constructor
  · rw [Ray.first_origin c rfl rfl ho,hk,hp]
    ring
  rw [Ray.second_origin c rfl rfl ho he,hk,hp,Ray.rate,Ray.curvature]
  norm_num

example : ∃ N, ∀ z : ℝ, 0 ≤ z → LastShift.Complete 5 4 7 N z :=
  Ray.whole_axis (by decide) (by decide) (by decide) (by decide)

example : ∃ N, ∀ z ∈ cap 2 4, LastShift.Complete 2 4 7 N z :=
  Ray.cap_table (by decide) (by decide) (by decide)

example : ∃ N, ∀ z, z ∈ LongPattern.window 5 4 7 ↔
    LongPattern.WindowTest 5 4 7 N z :=
  Ray.test (by decide) (by decide) (by decide)

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    Joint.Pieces (fun z => z ∈ LongPattern.window P K J) :=
  Ray.pieces hp hk hj

example (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) :
    {x : ℝ × Center | x.1 ∈ valid P K ∧ x.2.k ≤ J ∧
      Joint.contact P K x.2 x.1}.Finite :=
  Ray.finite_pairs hp hk J

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∃ f : Joint.Law, f.num.natDegree ≤ J+1 ∧ f.den.natDegree ≤ J+1 ∧
      (∀ z : ℝ, 0 < z → 0 < Polynomial.aeval z f.den) ∧
      ∀ᶠ z : ℝ in atTop, IsGLB (LongPattern.scores P K J z) (f.value z) :=
  Ray.eventual_law hp hk hj

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∃ S : Set Center, S.Finite ∧
      ∀ᶠ z : ℝ in atTop, ∀ c, CriticalOrder.bandBest P K J c z ↔ c ∈ S :=
  Ray.eventual_winners hp hk hj

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    Ray.FiniteLaws P K J ↔ Ray.OneTable P K J :=
  Ray.finite_iff hp hk hj

example (hp : 1 ≤ P) (hk : 1 ≤ K) :
    (∃ N, LocalAxis.Table P K N univ) ↔
      LocalAxis.DetectsBoth P K ∧ Ray.FinalTest P K :=
  Ray.global_test hp hk
