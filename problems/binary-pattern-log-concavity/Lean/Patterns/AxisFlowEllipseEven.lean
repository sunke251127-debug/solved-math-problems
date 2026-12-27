import Patterns.AxisFlowEllipseFree

/-!
# Evenness of the modulus bound

Reflecting the angle keeps the real part of the
half-width characteristic function and reverses
the imaginary part.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

theorem ellipse_real_neg (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    (ellipseStep p x (-t)).re=(ellipseStep p x t).re := by
  apply mul_left_cancel₀ (Density.words_pos hp hx hu).ne'
  rw [← ellipse_real_sum hp hx hu,← ellipse_real_sum hp hx hu]
  simp only [ellipseAngle,mul_neg,Real.cos_neg]

theorem ellipse_imag_neg (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    (ellipseStep p x (-t)).im= -(ellipseStep p x t).im := by
  have hh := ellipse_imag_sum hp hx hu (-t)
  have ht := ellipse_imag_sum hp hx hu t
  simp only [ellipseAngle,mul_neg,Real.sin_neg,sum_neg_distrib] at hh ht
  apply mul_left_cancel₀ (Density.words_pos hp hx hu).ne'
  linarith only [hh,ht]

theorem ellipse_cut_neg (hx : 0 < x) (t : ℝ) : waveCut x (-t)^2=waveCut x t^2 := by
  simp only [waveCut,waveDecay,div_pow,wave_dist_sq hx,Real.cos_neg]

theorem ellipse_even (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (e t : ℝ) :
    ellipseCap p x e t=ellipseCap p x e |t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  rw [abs_of_nonpos ht]
  simp only [ellipseCap,ellipse_cut_neg hx,ellipseLoss,ellipse_norm,
    ellipse_real_neg hp hx hu,ellipse_imag_neg hp hx hu,neg_sq]

theorem ellipse_modulus (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (he : 0 < e) (hf : e < 1) (hd : 0 ≤ saddleLoss p x)
    (hl : (p:ℝ)*|t| ≤ 2*π) (ha : ‖A‖^2 ≤ ellipseCap p x e t) :
    ‖A‖^2*(1+ellipseChord p |t|^2*Density.spread p x e) ≤ 1 := by
  have hv := Density.spread_pos hp hx hu he hf
  rw [ellipse_even hp hx hu] at ha
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans
    (ellipse_attenuation hp hx hu he hf hd (abs_nonneg t) hl)

end Patterns.Weighted.AxisFlow
