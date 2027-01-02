import Patterns.AxisPressureScaled
import Patterns.AxisPressureWitness

/-!
# A uniform density obstruction above the trial weight

The cutoff 23/25 is strictly larger than the profile reached
at the chosen radius. Consequently every valid point at or
above 2000 p² must have reference less than 23/25.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Axis Set

variable {p P K : ℕ} {z : ℝ}

theorem trial_profile (hp : 55 ≤ p) (hz : 2000*(p:ℝ)^2 ≤ z) :
    ∃ x ∈ Ioo (0:ℝ) 1, Density.profile p x z < 23/25 := by
  have hp' : 0 < p := by omega
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  obtain ⟨x,hx,ht,he⟩ := test_root hp hz
  have h := ht.trans_lt (trial_range hp).2
  refine ⟨x,⟨hx,h⟩,?_⟩
  rw [Density.profile,exact_share hp hz' hx h he,
    div_lt_iff₀ (spread_pos hp' hx h (by norm_num) (by norm_num)),
    scale_mean hp',scale_spread hp',mul_pow,mul_left_comm (23/25:ℝ)]
  have hd : (1:ℝ)/p ≤ 1/55 :=
    div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hp)
  exact mul_lt_mul_of_pos_left (scaled_comparison (width_pos hp' hx h).le
    (width_le hp ht) hd (geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le h hp'.ne')).le
    (geometric_cutoff hp hz hx ht he)) (by positivity)

theorem trial_bound (hp : 1 ≤ P) (hl : P ≤ p) (ht : 55 ≤ p)
    (hz : 2000*(p:ℝ)^2 ≤ z) (hv : z ∈ valid P K) : reference P K z < 23/25 := by
  have hp' : 0 < p := by omega
  obtain ⟨_,hx,he⟩ := trial_profile ht hz
  exact (valid_profile hp (lt_of_lt_of_le (by positivity) hz) hv hl hx).trans_lt he

end Patterns.Weighted.AxisPressure
