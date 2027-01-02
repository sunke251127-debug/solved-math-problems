import Patterns.LongPatternApplications

/-!
Boundary constants in the length exclusion. Scores are counted
before trimming the row. All four orientations remain arbitrary.
-/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.LongPattern Set

-- The endpoints of the two examples in the guide.
example : bound 1 2 = 1024 := by
  have h : ⌈32*((1:ℝ)+3)^2*2⌉₊ = 1024 := by
    rw [Nat.ceil_eq_iff (by decide)]
    norm_num
  rw [bound,Nat.cast_one,h]
  decide

example : bound 8 3 = 11616 := by
  have h : ⌈32*((8:ℝ)+3)^2*3⌉₊ = 11616 := by
    rw [Nat.ceil_eq_iff (by decide)]
    norm_num
  rw [bound,show ((8:ℕ):ℝ) = 8 by norm_num,h]
  decide

-- No loss of the 1/3 margin at the boundary, including a zero lower score.
example (c : Center) (hk : c.k = 1) (hp : c.p = 1024)
    (hi : 0 < c.row 2 c.k) : reference 1 1 2 + 1/(3*(c.n:ℝ)) ≤ c.gap 2 := by
  apply third le_rfl le_rfl (by norm_num) ⟨c.hp,c.hk⟩ (by omega) _ hi
  norm_num [hk,hp]

-- The three scores can be compared even before the extra pattern fits.
example {Z : ℝ} (w : Family Z) {n k : ℕ} (hp : 5 ≤ w.a+w.b)
    (hz : 32*((k:ℝ)+3)^2*w.z ≤ ((w.a+w.b:ℕ):ℝ))
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hi : 0 < w.words n k) :
    column w.model (w.correction true) k < w.gap true n k :=
  strict w true hp hz hn hk hi

-- A detected failure with bounded score has a strict upper limit on p.
example {P K J : ℕ} {c : Center} (hp : 1 ≤ P) (hk : 1 ≤ K) (hi : c.k ≤ J)
    {z U : ℝ} (hz : z ∈ Icc 0 U) (hf : fails P K c z) :
    c.p < bound J U :=
  below hp hk hz.1 hz.2 hf.1 hi hf.2.1 hf.2.2.le

example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (U : ℝ) :
    Patterns.Weighted.LocalAxis.PatternTail P K U :=
  pattern_tail hp hk U
