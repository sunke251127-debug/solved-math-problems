import Patterns.AxisFlowWaveIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Continuity of all the waves on a positive circle

Use the absolutely summable majorant at the
real radius. This avoids any regularity condition
on a global choice of characteristic roots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

theorem ArcSeries.on_circle {f : ℕ → ℝ} {F : ℂ → ℂ} (h : ArcSeries f F)
    (hx : 0 < x) (hu : x < 1) : Continuous (fun t => F (arcPoint x t)) := by
  have he := Complex.norm_of_nonneg hx.le
  have hs := (h (x:ℂ) (by rwa [he]) (by rwa [he])).summable.norm
  have hw : (fun t => F (arcPoint x t)) =
      fun t => ∑' j : ℕ, (f j:ℂ)*arcPoint x t^j := by
    funext t
    exact (h (arcPoint x t) (by rwa [arc_norm hx.le]) (by rwa [arc_norm hx.le])).tsum_eq.symm
  rw [hw]
  refine continuous_tsum (f:=fun j t => (f j:ℂ)*arcPoint x t^j) ?_ hs ?_
  · intro j
    unfold arcPoint
    fun_prop
  intro j t
  simp only [norm_mul,norm_pow,he,arc_norm hx.le,le_refl]

theorem WaveMode.continuous (m : WaveMode) (a : ArcPanel) (c : Center) (z : ℝ)
    (hi : 1 ≤ i) :
    Continuous (fun t => m.input a c z i (arcPoint a.radius t)) := by
  cases m with
  | count => exact (arc_words c i z).on_circle a.radius_pos a.radius_lt
  | move => exact (a.diff_series c hi z).on_circle a.radius_pos a.radius_lt
  | rate => exact (a.rate_series c hi z).on_circle a.radius_pos a.radius_lt

theorem WavePart.continuous (w : WavePart) (m : WaveMode) (a : ArcPanel)
    (hk : 2 ≤ c.k) (z : ℝ) :
    Continuous (fun t => w.integrand m a c z (arcPoint a.radius t)) := by
  have hl := m.continuous a c z (by omega : 1 ≤ c.k-1)
  have hm := m.continuous a c z c.hk
  have hr := m.continuous a c z (by omega : 1 ≤ c.k+1)
  cases w <;> simp only [integrand,combine,blend] <;> fun_prop

end Patterns.Weighted.AxisFlow
