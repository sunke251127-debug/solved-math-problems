import Patterns.LongPatternMargin
import Patterns.AxisWords

/-!
# A uniform 1/(3n) separation from the two-term reference

The column gain is affine in the column limit with a nonnegative
coefficient. Replacing the limit by D works even when D is negative.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis

variable {P K : ℕ} {z : ℝ} {c : Center}

theorem reference_margin (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hc : c.fits P K) (hl : 5 ≤ c.p) (h : 32*((c.k:ℝ)+3)^2*z ≤ c.p)
    (hb : 0 < c.row z c.k) :
    reference P K z + ((c.k:ℝ)+1-reference P K z)/(((c.k:ℝ)+3)*c.n) ≤ c.gap z := by
  let w := c.atWeight z hz
  let g := column w.model (w.correction false) c.k
  have hd : reference P K z ≤ g := by
    rw [reference_eq hp hk hz]
    exact w.envelope_le_column P hp z hz hc.1 le_rfl K c.k hk hc.2
  have he : g + ((c.k:ℝ)+1-g)*(retained c.k/c.n) ≤ c.gap z :=
    (margin w false hl h c.hn c.hk hb).2
  have hn : (1:ℝ) ≤ c.n := by exact_mod_cast c.hn
  have hr : retained c.k/c.n ≤ 1 := by
    rw [div_le_one (by linarith : (0:ℝ) < c.n)]
    exact (show retained c.k ≤ 1 from (div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) c.k])).trans hn
  rw [show ((c.k:ℝ)+1-reference P K z)/(((c.k:ℝ)+3)*c.n) =
      ((c.k:ℝ)+1-reference P K z)*(retained c.k/c.n) by
    simp only [retained,div_eq_mul_inv,mul_inv]; ring]
  linarith only [he,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hr)]

theorem retained_gain (P : ℕ) (z : ℝ) {k : ℕ} (hk : 1 ≤ K) (hi : K ≤ k) :
    (k:ℝ)+3 ≤ 3*((k:ℝ)+1-reference P K z) := by
  have hd : reference P K z ≤ scale 1 K := min_le_left _ _
  rcases eq_or_lt_of_le (hk.trans hi) with h|h
  · have hK : K = 1 := by omega
    rw [hK] at hd ⊢
    norm_num [scale] at hd
    rw [← h]
    norm_num
    linarith only [hd]
  have he : scale 1 K ≤ 1 := by
    rw [scale,div_le_one (by positivity)]
    linarith
  have hh : (2:ℝ) ≤ k := by exact_mod_cast h
  linarith only [hh,hd,he]

theorem third (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hc : c.fits P K) (hl : 5 ≤ c.p) (h : 32*((c.k:ℝ)+3)^2*z ≤ c.p)
    (hb : 0 < c.row z c.k) :
    reference P K z + 1/(3*(c.n:ℝ)) ≤ c.gap z := by
  have hn : (0:ℝ) < c.n := by exact_mod_cast c.hn
  refine le_trans ?_ (reference_margin hp hk hz hc hl h hb)
  apply add_le_add_right
  field_simp
  exact retained_gain P z hk hc.2

end Patterns.Weighted.LongPattern
