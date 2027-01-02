import Patterns.AxisFlowWaveWidth

/-!
# Bounding two removed arcs by one integral

An absolute bound is needed only outside the
retained interval. Its integral over the full
circle is a valid common upper bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

theorem wave_restrict {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ t, 0 ≤ g t) (hu : 0 ≤ u) (hv : u ≤ π)
    (hd : ∀ t : ℝ, u ≤ |t| → |t| ≤ π → ‖f t‖ ≤ g t) :
    ‖(∫ t in -π..π, f t) - ∫ t in -u..u, f t‖ ≤ ∫ t in -π..π, g t := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hj (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hl : ‖∫ t in -π..-u, f t‖ ≤ ∫ t in -π..-u, g t := by
    apply intervalIntegral.norm_integral_le_of_norm_le (neg_le_neg hv) _ (hj _ _)
    apply Eventually.of_forall
    intro t ht
    obtain ⟨ht,ht'⟩ := ht
    apply hd
    · rw [abs_of_nonpos (by linarith : t ≤ 0)]
      linarith
    rw [abs_of_nonpos (by linarith : t ≤ 0)]
    linarith
  have hr : ‖∫ t in u..π, f t‖ ≤ ∫ t in u..π, g t := by
    apply intervalIntegral.norm_integral_le_of_norm_le hv _ (hj _ _)
    apply Eventually.of_forall
    intro t ht
    exact hd t (ht.1.le.trans (le_abs_self _)) (by rw [abs_of_nonneg (hu.trans ht.1.le)]; exact ht.2)
  have hm : 0 ≤ ∫ t in -u..u, g t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hp t)
  rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    intervalIntegral.integral_symm u π,sub_neg_eq_add]
  apply (norm_add_le _ _).trans
  rw [← intervalIntegral.integral_add_adjacent_intervals (hj (-π) u) (hj u π),
    ← intervalIntegral.integral_add_adjacent_intervals (hj (-π) (-u)) (hj (-u) u)]
  linarith only [hl,hm,hr]

end Patterns.Weighted.AxisFlow
