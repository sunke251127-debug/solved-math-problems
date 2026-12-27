import Patterns.AxisFlowWaveAbsolute
import Patterns.AxisFlowWaveAt

/-!
# The positive root as a majorant at every angle

Taking absolute values of the finite steps
returns the ordinary weight at the real radius.
Its positive characteristic root gives the same
recurrence bound for the whole circle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem wave_steps_sum (p : ℕ) (hu : x < 1) :
    ∑ j ∈ range p, x^(j+1) = Density.words p x := by
  have he := arc_step_real p x hu
  unfold arcStep at he
  exact_mod_cast he

theorem wave_steps_norm (p : ℕ) (hu : x < 1) (hn : ‖X‖ = x) :
    ‖arcStep p X‖ ≤ Density.words p x := by
  unfold arcStep
  apply (norm_sum_le _ _).trans
  simp only [norm_pow,hn]
  exact (wave_steps_sum p hu).le

theorem wave_cost_norm (p : ℕ) (hx : 0 < x) (hu : x < 1) (hn : ‖X‖ = x) :
    ‖arcCost p X‖ ≤ p*Density.words p x := by
  unfold arcCost
  apply (norm_sum_le _ _).trans
  rw [← wave_steps_sum p hu,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [norm_mul,← Nat.cast_add_one,Complex.norm_natCast,norm_pow,hn]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj)) (by positivity)

theorem wave_budget (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (hn : ‖X‖ = x) :
    WaveBudget (arcStep p X) (z*X^p) (Density.root p z x) := by
  have hr := wave_root_pos hp hx hu hz
  refine ⟨hr,?_⟩
  rw [norm_mul,Complex.norm_of_nonneg hz.le,norm_pow,hn,Density.characteristic p hx hz]
  exact add_le_add (mul_le_mul_of_nonneg_right (wave_steps_norm p hu hn) hr.le) le_rfl

theorem wave_words_le (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    Density.words p x ≤ Density.root p z x := by
  have h := (wave_budget hp hx hu hz (Complex.norm_of_nonneg hx.le)).step
  rwa [arc_step_real p x hu,Complex.norm_of_nonneg (Density.words_pos hp hx hu).le] at h

end Patterns.Weighted.AxisFlow
