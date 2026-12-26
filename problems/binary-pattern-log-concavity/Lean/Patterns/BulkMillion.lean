import Patterns.BulkWindow
import Patterns.DensitySharp

/-!
# Two readable corollaries of the exponential bound

No search over pattern lengths is involved. The theorem for literal
words uses the two logarithmic derivatives of the limiting series ratio.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real Weighted

theorem million (P : ℕ) : 1000000 < window P := by
  apply lt_of_lt_of_le _ (monotone (le_refl (51:ℝ)) (le_max_left 51 (P:ℝ)))
  unfold bound
  have hc : 0 ≤ correction (1/51) := by norm_num [correction]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg hc 7) (by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial,correction]

theorem rational (P : ℕ) : 72*((P:ℝ)+35)^2 + 145800 ≤ window P := by
  unfold window
  apply le_trans _ (quadratic (show 0 < max 51 (P:ℝ) by positivity))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add (le_max_right _ _) le_rfl) 2)
    (by norm_num)) le_rfl

theorem profile_strict {P p : ℕ} {x z : ℝ} (hp : 0 < p) (hP : P ≤ p)
    (hx : 0 < x) (h : x < 1) (hz : 0 < z) (hu : z ≤ window P) : 1 < profile p x z :=
  lt_of_not_ge fun hd => (window_le hp hP).not_gt ((dip_bound hp hx h hz hd).trans_le hu)

theorem words_strict {Z : ℝ} (w : Family Z) {P : ℕ} {x : ℝ} (hP : P ≤ w.a+w.b)
    (hx : 0 < x) (h : x < 1) (hz : 0 < w.z) (hu : w.z ≤ window P) :
    1 < wordProfile w x := by
  rw [wordProfile_eq w hx h hz]
  exact profile_strict w.hp hP hx h hz hu

end Patterns.Density.Barrier
