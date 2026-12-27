import Patterns.UniformCount

/-! The activity is arbitrary. Both sides of the maximum can be active. -/

open Patterns Patterns.Weighted Patterns.Weighted.Axis

variable {P K J : ℕ} {c : Center} {z y : ℝ}

example : Uniform.bound 2 4 7 = 208000 := by decide
example : Uniform.bound 16 4 7 = 4915200 := by decide
example (P J : ℕ) : Uniform.bound P 1 J = 104*(J+3)^3*P := by
  simp [Uniform.bound,Uniform.start]

example (hz : 0 ≤ z) (hp : 16*(c.k+3) ≤ c.p) (hb : 0 < c.row z c.k) :
    c.gap 0 - 8704*((c.k:ℝ)+3)^5*z/(c.p:ℝ)^2 ≤ c.gap z :=
  Uniform.fall hz hp hb

example (hz : 0 ≤ z) (hc : c.fits 2 4) (hk : c.k ≤ 7)
    (hp : 208000 ≤ c.p) (hb : 0 < c.row z c.k) :
    reference 2 4 z + 1/(3*(c.n:ℝ)) ≤ c.gap z :=
  Uniform.third (by decide) (by decide) hz hc hk
    ((show Uniform.bound 2 4 7 = 208000 by decide).le.trans hp) hb

example (hP : 1 ≤ P) (hK : 1 ≤ K) (hz : 0 ≤ z)
    (hc : c.fits P K) (hk : c.k ≤ J) (hb : 0 < c.row z c.k)
    (he : c.gap z ≤ reference P K z) :
    c.p < min (LongPattern.bound J z) (Uniform.bound P K J) :=
  Uniform.combined hP hK hz hc hk hb he

example (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z) :
    ∃ y, IsLeast (Uniform.valuesAt P K J (Uniform.bound P K J) z) y ∧
      IsGLB (LongPattern.scores P K J z) y ∧
      LastShift.attaining P K J z y ⊆ ↑(IntegerSearch.table P K J (Uniform.bound P K J) z) :=
  Uniform.search hP hK hj hz

example (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z) :
    Uniform.solves P K J (min (LongPattern.bound J z) (Uniform.bound P K J)) z :=
  Uniform.smaller hP hK hj hz

example (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z)
    (hy : IsGLB (LongPattern.scores P K J z) y) :
    (LastShift.attaining P K J z y).ncard ≤ LastShift.budget J (Uniform.bound P K J) :=
  (Uniform.band_count hP hK hj hz hy).2

example (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z) :
    z ∈ LongPattern.window P K J ↔
      ∀ c ∈ IntegerSearch.table P K J (Uniform.bound P K J) z,
        0 < c.row z c.k → reference P K z ≤ c.gap z :=
  Uniform.threshold hP hK hj hz
