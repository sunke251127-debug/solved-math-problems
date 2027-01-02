import Patterns.UniformSlope
import Patterns.UniformGap
import Patterns.LongPatternBound

/-!
# One pattern cutoff for the entire nonnegative axis

Only the actual score is bounded. The threshold holds simultaneously
for all word lengths and nonnegative real activities. The retained 1/(3n)
also excludes every tie with or below the reference.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Axis

variable {P K J : ℕ} {z : ℝ} {c : Center}

theorem third (hP : 1 ≤ P) (hK : 1 ≤ K) (hz : 0 ≤ z)
    (hc : c.fits P K) (hk : c.k ≤ J) (hl : bound P K J ≤ c.p)
    (hb : 0 < c.row z c.k) :
    reference P K z + 1/(3*(c.n:ℝ)) ≤ c.gap z := by
  have hp := long hP hk hl
  rcases le_or_gt (z/(P:ℝ)^2) (start K:ℝ) with ht|ht
  · exact LongPattern.third hP hK hz hc (by omega) (small hP hk hz hl ht) hb
  have hd := drop hK hc.2 ((Nat.cast_nonneg _).trans_lt ht) ht.le
  have he := large hP hc.2 hk hz hl
  linarith only [lower hz hp hb,hd,he]

theorem excluded (hP : 1 ≤ P) (hK : 1 ≤ K) (hz : 0 ≤ z)
    (hc : c.fits P K) (hk : c.k ≤ J) (hl : bound P K J ≤ c.p)
    (hb : 0 < c.row z c.k) : reference P K z < c.gap z := by
  have hn : (0:ℝ) < c.n := by exact_mod_cast c.hn
  exact (lt_add_of_pos_right _ (by positivity : 0 < 1/(3*(c.n:ℝ)))).trans_le
    (third hP hK hz hc hk hl hb)

theorem below (hP : 1 ≤ P) (hK : 1 ≤ K) (hz : 0 ≤ z)
    (hc : c.fits P K) (hk : c.k ≤ J) (hb : 0 < c.row z c.k)
    (he : c.gap z ≤ reference P K z) : c.p < bound P K J :=
  lt_of_not_ge fun hl => he.not_gt (excluded hP hK hz hc hk hl hb)

theorem combined (hP : 1 ≤ P) (hK : 1 ≤ K) (hz : 0 ≤ z)
    (hc : c.fits P K) (hk : c.k ≤ J) (hb : 0 < c.row z c.k)
    (he : c.gap z ≤ reference P K z) :
    c.p < min (LongPattern.bound J z) (bound P K J) :=
  lt_min (LongPattern.below hP hK hz le_rfl hc hk hb he) (below hP hK hz hc hk hb he)

end Patterns.Weighted.Uniform
