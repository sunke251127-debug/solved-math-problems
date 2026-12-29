import Patterns.AxisFlowFarWords

/-!
# Converting a word estimate into a share bound

The lower bound uses the starting width P. The
actual width may be larger. The width loss of
3/25 includes the small quadratic share correction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_share_floor (hp : 18 ≤ P) (hm : P ≤ 54) (hw : P ≤ p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (he : Density.share p x z ≤ 1/10^13) :
    (P:ℝ)-3/25 ≤ 2*(P:ℝ)*Real.sqrt (z/(P:ℝ)^2)*Density.share p x z := by
  have ha : (18:ℝ) ≤ P := by exact_mod_cast hp
  have hb : (P:ℝ) ≤ 54 := by exact_mod_cast hm
  have ht : 0 < (P:ℝ) := by linarith only [ha]
  have hf := (Density.share_bounds (show 0 < p by omega) hx hu hz).1
  have hc : 0 ≤ thinCenter p x := (Real.exp_pos _).le
  have h₁ : (9999/10000:ℝ)^2 ≤ 1-Density.share p x z^2 := by
    linarith only [pow_le_pow_left₀ hf.le he 2]
  have h₂ : thinCenter p x*((P:ℝ)-1/9) ≤ Density.words p x :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr hw) (1/9)) hc).trans
      (far_words (hp.trans hw) hx hu)
  have h₃ : 0 ≤ (P:ℝ)-1/9 := by linarith only [ha]
  have h₄ := mul_le_mul h₁ (pow_le_pow_left₀ (mul_nonneg hc h₃) h₂ 2)
    (sq_nonneg _) ((sq_nonneg _).trans h₁)
  rw [← thin_identity p hx hz,mul_pow (thinCenter p x),thin_center_sq hx p] at h₄
  have hs : (P:ℝ)^2*(z/(P:ℝ)^2)=z := mul_div_cancel₀ _ (by positivity)
  apply le_trans (show (P:ℝ)-3/25 ≤ 9999/10000*((P:ℝ)-1/9) by linarith only [hb])
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (2*(P:ℝ)*_),mul_pow (2*(P:ℝ)),Real.sq_sqrt (by positivity),mul_pow (2:ℝ),
    mul_assoc (2^2:ℝ),hs]
  apply le_of_mul_le_mul_right _ (pow_pos hx p)
  linarith only [h₄]

theorem FarCandidate.share_floor (h : FarCandidate P K c z x b) (hs : ¬LongWord c) :
    (P:ℝ)-3/25 ≤ 2*(P:ℝ)*Real.sqrt (z/(P:ℝ)^2)*Density.share c.p x z :=
  far_share_floor h.region.1 (h.fits.1.trans h.data.small) h.fits.1 h.data.center.1.1
    h.data.center.1.2 h.data.weight (h.short_needed hs).2.1

end Patterns.Weighted.AxisFlow
