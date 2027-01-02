import Patterns.AxisFlowFrameSlice

/-!
# Reflection of the marked waves

The coefficient series have real coefficients in
all three modes. Reflection is proved before any
choice of the characteristic roots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

theorem track_point (x t : ℝ) : conj (arcPoint x t) = arcPoint x (-t) := by
  simp [arcPoint,← Complex.exp_conj]

theorem track_phase (n : ℕ) (t : ℝ) : conj (arcPhase n t) = arcPhase n (-t) := by
  simp [arcPhase,← Complex.exp_conj]

theorem ArcSeries.reflect {a : ℕ → ℝ} {H : ℂ → ℂ} (hh : ArcSeries a H)
    (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    conj (H (arcPoint x t)) = H (arcPoint x (-t)) := by
  have he (v : ℝ) := hh (arcPoint x v) (by rwa [arc_norm hx.le]) (by rwa [arc_norm hx.le])
  have hs := Complex.hasSum_conj'.mpr (he t)
  simp only [map_mul,Complex.conj_ofReal,map_pow,track_point] at hs
  exact hs.unique (he (-t))

theorem WaveMode.reflect (m : WaveMode) (a : ArcPanel) (c : Center) (z : ℝ)
    (hi : 1 ≤ i) (t : ℝ) :
    conj (m.input a c z i (arcPoint a.radius t)) =
      m.input a c z i (arcPoint a.radius (-t)) := by
  cases m with
  | count => exact (arc_words c i z).reflect a.radius_pos a.radius_lt t
  | move => exact (a.diff_series c hi z).reflect a.radius_pos a.radius_lt t
  | rate => exact (a.rate_series c hi z).reflect a.radius_pos a.radius_lt t

theorem WavePart.reflect (w : WavePart) (m : WaveMode) (a : ArcPanel)
    (hk : 2 ≤ c.k) (z t : ℝ) :
    conj (w.integrand m a c z (arcPoint a.radius t)) =
      w.integrand m a c z (arcPoint a.radius (-t)) := by
  have hl := m.reflect a c z (by omega : 1 ≤ c.k-1) t
  have hm := m.reflect a c z c.hk t
  have hr := m.reflect a c z (by omega : 1 ≤ c.k+1) t
  have ht : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  cases w <;> simp [integrand,combine,blend,hl,hm,hr,ht]

end Patterns.Weighted.AxisFlow
