import Patterns.AxisFlowGeoBounds
import Patterns.AxisFlowGeoMiddle

/-!
# Two choices of the common test value

In the central range choose one tenth of the
width. The variance is bounded by an affine function
of the total displacement. Beyond the central range
the displacement itself gives a uniform variance bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

theorem displacement_eq (hp : 0 < p) (hq : 0 < q) (hu : q < 1) :
    displacement p q = (p:ℝ)*(midLoss p q-1/(p:ℝ)/2) := by
  have hp' : 0 < (p:ℝ) := by positivity
  rw [displacement,mul_sub,midLoss_eq hp hq hu,← mul_div_assoc,← mul_div_assoc,
    mul_one,div_self hp'.ne']
  ring

theorem early_price (hp : 55 ≤ p) (hq : 0 < q) (hu : q < 1)
    (ht : 9/40 ≤ timeScale p q) (hw : timeScale p q ≤ 17/40) :
    variance p q+2*displacement p q^2 ≤ 732/1000*p*displacement p q := by
  have hp' : 0 < p := by omega
  have he := mul_le_mul_of_nonneg_left ((geometric_band hp hq hu).early ht hw)
    (sq_nonneg (p:ℝ))
  rw [mul_add,mul_div_cancel₀ _ (by positivity)] at he
  rw [displacement_eq hp' hq hu]
  linarith only [he]

theorem VarianceLine.early (h : VarianceLine p i q u v) (hp : 55 ≤ p)
    (hq : 0 < q) (hu : q < 1)
    (ht : 9/40 ≤ timeScale p q) (hw : timeScale p q ≤ 17/40) :
    v ≤ (i:ℝ)*(p:ℝ)^2/50 + 332/1000*p*(i*(p:ℝ)/2-u) := by
  obtain ⟨l,hl,_,he,hv⟩ := h
  rw [he]
  linarith only [hv ((p:ℝ)/10),mul_le_mul_of_nonneg_left (early_price hp hq hu ht hw) hl]

theorem VarianceLine.late (h : VarianceLine p i q u v) (hp : 55 ≤ p)
    (hq : 0 < q) (hu : q < 1) (ht : 17/40 ≤ timeScale p q) :
    v ≤ (i:ℝ)*(p:ℝ)^2/12 := by
  have hp' : 0 < p := by omega
  have hb := geometric_band hp hq hu
  have ht₁ := (div_le_iff₀ (by positivity : 0 < (p:ℝ)^2)).mp (hb.ceiling (by linarith only [ht]))
  have ht₂ : 2*displacement p q^2 ≤ (p:ℝ)^2/12 := by
    rw [displacement_eq hp' hq hu]
    linarith only [mul_le_mul_of_nonneg_right (hb.late ht) (sq_nonneg (p:ℝ))]
  obtain ⟨l,hl,hi,_,hv⟩ := h
  linarith only [hv (displacement p q),mul_le_mul_of_nonneg_left ht₁ hl,
    mul_le_mul_of_nonneg_left ht₂ (sub_nonneg.mpr hi)]

end Patterns.Weighted.AxisFlow
