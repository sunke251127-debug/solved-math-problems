import Patterns.LongPatternReference
import Patterns.LocalRectangle

/-!
# An explicit cutoff for patterns at bounded scores

This proves the fixed-score input to the rectangle theorem. No
interpolation to nonintegral lengths or quantifier elimination
is needed for this cutoff.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis LocalAxis Joint Set

def bound (J : ℕ) (U : ℝ) := max 5 ⌈32*((J:ℝ)+3)^2*U⌉₊

variable {P K J : ℕ} {z U : ℝ} {c : Center}

theorem excluded (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (hc : c.fits P K) (hi : c.k ≤ J) (hl : bound J U ≤ c.p)
    (hb : 0 < c.row z c.k) : reference P K z < c.gap z := by
  have hl' := max_le_iff.mp hl
  have he : 32*((c.k:ℝ)+3)^2*z ≤ c.p := calc
    _ ≤ 32*((J:ℝ)+3)^2*U := by gcongr
    _ ≤ _ := (Nat.le_ceil _).trans (Nat.cast_le.mpr hl'.2)
  have hn : (0:ℝ) < c.n := by exact_mod_cast c.hn
  exact (lt_add_of_pos_right _ (by positivity : 0 < 1/(3*(c.n:ℝ)))).trans_le
    (third hp hk hz hc hl'.1 he hb)

theorem below (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (hc : c.fits P K) (hi : c.k ≤ J) (hb : 0 < c.row z c.k)
    (he : c.gap z ≤ reference P K z) : c.p < bound J U :=
  lt_of_not_ge fun hl => he.not_gt (excluded hp hk hz hu hc hi hl hb)

theorem optimizer_lt (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (ho : optimizer P K c z) : c.p < bound c.k z :=
  below hp hk hz le_rfl ho.1 le_rfl ho.2.1 (optimizer_le hp hk hz ho)

theorem pattern_tail (hp : 1 ≤ P) (hk : 1 ≤ K) (U : ℝ) : PatternTail P K U := by
  intro J
  refine ⟨bound J U,?_⟩
  intro z hz c hc hJ hl _ hb
  exact excluded hp hk (zero_le_one.trans hz.1) hz.2 hc hJ hl.le hb

end Patterns.Weighted.LongPattern
