import Patterns.AxisFlowTinyAverage

/-!
# Locating the second root from the centered equation

If the sum of the two coefficients is close to one,
the real part of each coefficient is close to its
upper bound. This works for every positive radius
below one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_linear (hq : 0 ≤ q) (hw : q ≤ 1) (ha : ‖X‖ ≤ 1-q)
    (hb : ‖Y‖ ≤ q) (hc : ‖X+Y-1‖ ≤ 1/10^14) :
    ‖X-↑(1-q:ℝ)‖ ≤ 1/2000000 := by
  have hr := (Complex.re_le_norm Y).trans hb
  have hm : ‖1-(X+Y)‖ ≤ 1/10^14 := by rw [norm_sub_rev]; exact hc
  have hd := (Complex.re_le_norm (1-(X+Y))).trans hm
  rw [Complex.sub_re,Complex.one_re,Complex.add_re] at hd
  have he : 1-q-X.re ≤ 1/10^14 := by linarith only [hd,hr]
  have hf := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hi : ‖X-↑(1-q:ℝ)‖^2 = ‖X‖^2+(1-q)^2-2*(1-q)*X.re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hu : ‖X-↑(1-q:ℝ)‖^2 ≤ 2/10^14 := by
    linarith only [hi,hf,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hw),hq]
  by_contra! ht
  linarith only [hu,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2000000) ht.le 2]

theorem PhasePair.tiny_other (h : PhasePair p x e t A B)
    (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (he : 0 < e) (hf : e < 1)
    (hl : t^2*Density.spread p x e ≤ 1/10^14) :
    ‖B+(waveRatio e:ℂ)‖ ≤ 1/1000000 := by
  obtain ⟨hq,hw⟩ := wave_ratio_range he hf
  have hn := phase_centered hp hx hu he hf t
  have hv := mul_nonneg (sq_nonneg t) (Density.spread_pos hp hx hu he hf).le
  have hd := tiny_linear hq.le hw.le (phase_linear_le hp hx hu he hf t)
    (phase_constant_le hx hu he hf p t)
    (by linarith only [hn,hl,mul_le_mul_of_nonneg_right hw.le hv])
  have ha := (h.distance hp hx hu he hf (by linarith only [hl,hq])).1
  rw [h.lin] at hd
  rw [show B+(waveRatio e:ℂ) = (A+B-↑(1-waveRatio e:ℝ))-(A-1) by push_cast; ring]
  apply (norm_sub_le _ _).trans
  linarith only [ha,hd,hl]

end Patterns.Weighted.AxisFlow
