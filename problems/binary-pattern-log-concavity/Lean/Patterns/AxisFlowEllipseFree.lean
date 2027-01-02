import Patterns.AxisFlowEllipseVariance

/-!
# Adding the free geometric variance

The unit step is covered by the same sine chord.
Use the exact reciprocal of the squared attenuation
so the two losses add.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

theorem ellipse_free_eq (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    waveCut x t^2*(1+2*(1-Real.cos t)*phaseVar x) = 1 := by
  have hh := (sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le t))
  have hv : phaseVar x = x/(1-x)^2 := by
    have hh' := sub_pos.mpr hu
    unfold phaseVar Density.geom
    field_simp <;> ring
  rw [waveCut,waveDecay,div_pow,div_mul_eq_mul_div,div_eq_iff (pow_pos hh _).ne',
    wave_dist_sq hx,hv]
  have ht := sub_pos.mpr hu
  field_simp <;> ring

theorem ellipse_free_le (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) :
    waveCut x t^2*(1+ellipseChord p t^2*phaseVar x) ≤ 1 := by
  have hh := ellipse_cosine hp ht hl (u:=1)
    (by rw [abs_one]; exact_mod_cast hp)
  rw [one_pow,one_mul] at hh
  have hg := Density.geom_pos hx hu
  have hv : 0 ≤ phaseVar x := by unfold phaseVar; positivity
  refine le_trans ?_ (ellipse_free_eq hx hu t).le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hh hv]

theorem ellipse_add (hg : 0 ≤ g) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hh : g*(1+u) ≤ 1) (ht : v-u ≤ l) :
    g*(1-l)*(1+v) ≤ 1 := by
  linarith only [hh,mul_le_mul_of_nonneg_left ht hg,mul_nonneg hg (mul_nonneg hl hv)]

theorem ellipse_attenuation (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (he : 0 < e) (hf : e < 1) (hd : 0 ≤ saddleLoss p x)
    (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) :
    ellipseCap p x e t*(1+ellipseChord p t^2*Density.spread p x e) ≤ 1 := by
  have hv := Density.spread_pos hp hx hu he hf
  have hh := ellipse_spread hp hx hu he hf hd ht hl
  have hn : 0 ≤ Density.spread p x e-phaseVar x := by
    have hw := Density.variance_nonneg hp hx hu
    have hm : 0 ≤ 1-e^2 := sub_nonneg.mpr (pow_le_one₀ he.le hf.le)
    rw [saddle_spread]
    unfold phaseVar fixedSpread
    linarith only [mul_nonneg he.le hw,mul_nonneg (mul_nonneg he.le hm) (sq_nonneg (saddleLoss p x))]
  unfold ellipseCap
  exact ellipse_add (sq_nonneg _) (by positivity) ((mul_nonneg (sq_nonneg _) hn).trans hh)
    (ellipse_free_le hp hx hu ht hl) (by rw [← mul_sub]; exact hh)

end Patterns.Weighted.AxisFlow
