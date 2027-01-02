import Patterns.AxisFlowTrackIntegral

/-!
# A lower bound on the standardized width

The saddle cutoff provides a lower bound for
the slot count times the radius. The free geometric
variance alone then controls the scale.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

theorem track_radius (hk : 278 ≤ k) (hp : 55 ≤ p)
    (hx : 0 < x) (hu : x < 1) (ht : 1 < ((k:ℝ)+2)^10*x^p) :
    64 ≤ (k:ℝ)*x := by
  have hh : (278:ℝ) ≤ k := by exact_mod_cast hk
  rcases le_total (1/4) x with ha|ha
  · exact (by norm_num : (64:ℝ) ≤ 278*(1/4)).trans
      (mul_le_mul hh ha (by norm_num) (by positivity))
  have hw : 1 < ((k:ℝ)+2)*x^5 := by
    by_contra! hs
    have hb := pow_le_one₀ (by positivity) hs (n:=10)
    rw [mul_pow,← pow_mul] at hb
    exact ht.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hu.le (by omega : 5*10 ≤ p)) (by positivity)).trans hb)
  have he := pow_le_pow_left₀ hx.le ha 4
  have hz := mul_le_mul_of_nonneg_left he (show 0 ≤ ((k:ℝ)+2)*x by positivity)
  linarith only [hz,hw,ha]

theorem SaddlePoint.free_le (h : SaddlePoint c z x) :
    x/(1-x)^2 ≤ Density.spread c.p x (Density.share c.p x z) := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  have hv := Density.variance_nonneg (show 0 < c.p from c.hp) hx hu
  have hm : 0 ≤ 1-Density.share c.p x z^2 := sub_nonneg.mpr (pow_le_one₀ he.le hf.le)
  have hg : x/(1-x)^2=Density.geom x*(1+Density.geom x) := by
    have ht := sub_pos.mpr hu
    unfold Density.geom
    field_simp <;> ring
  rw [saddle_spread,fixedSpread,hg]
  exact (le_add_of_nonneg_right (mul_nonneg he.le hv)).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg he.le hm) (sq_nonneg _)))

theorem SaddlePoint.sd_lower (h : SaddlePoint c z x) :
    (slotsAt c:ℝ)*x ≤ (waveSD c z x*(1-x))^2 := by
  rw [mul_pow,h.sd_square,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (pow_pos (sub_pos.mpr h.center.1.2) 2)).mp h.free_le) (slots_pos c).le

end Patterns.Weighted.AxisFlow
