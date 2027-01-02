import Patterns.PeakError

/-! It suffices for the proposed stationary data to have small residuals.
Both variables may range continuously over the allowed region. -/

noncomputable section
namespace Patterns.Density.Peak

variable {Y V C g h : ℝ}

theorem complete (hY : 0.0005+C^2/4 ≤ Y) (hV : 1.05 ≤ V)
    (hg : |g| ≤ 0.00000001) (hh : |h| ≤ 0.00000001) (d v : ℝ) :
    -(0.000000000001:ℝ) ≤ g*d+h*v + Y*d^2+V*v^2-C * |d| * |v| := by
  have hg' : -g*d ≤ 0.00000001 * |d| := by
    have hi := mul_le_mul_of_nonneg_right hg (abs_nonneg d)
    rw [← abs_mul] at hi
    linarith only [(abs_le.mp hi).1]
  have hh' : -h*v ≤ 0.00000001 * |v| := by
    have hi := mul_le_mul_of_nonneg_right hh (abs_nonneg v)
    rw [← abs_mul] at hi
    linarith only [(abs_le.mp hi).1]
  have hy := mul_le_mul_of_nonneg_right hY (sq_nonneg |d|)
  have hv := mul_le_mul_of_nonneg_right hV (sq_nonneg |v|)
  rw [← sq_abs d,← sq_abs v]
  linarith only [hy,hv,hg',hh',sq_nonneg (C * |d| - 2 * |v|),
    sq_nonneg (|d| - 0.00001),sq_nonneg (|v| - 0.0000001)]

structure Check (N m A B t r : ℝ) : Prop where
  multiplier : 0.95 ≤ m
  signs : 0 < B ∧ B < A
  extra : 0 ≤ Patterns.Density.Peak.extra m A B
  tailY : |Patterns.Density.Peak.tailY A B| ≤ 25
  tailA : |Patterns.Density.Peak.tailA A B| ≤ 200
  y : 0.0005+coefMix N m A B^2/4 ≤ coefY N m A
  a : 1.05 ≤ coefA N m B
  residualY : |linearY N m A B t r| ≤ 0.00000001
  residualA : |linearA N m A B t| ≤ 0.00000001

theorem Check.certify {N m A B t r y a q d : ℝ} (h : Check N m A B t r)
    (hN : 0 < N) (hy : 12 ≤ y) (ha : 0 < a) (hu : a ≤ 2)
    (hq : 0 ≤ q) (hq' : q ≤ 0.000003) (hh : |q-t| ≤ 0.000003 * |y-A|)
    (ht : t-t/r*(y-A) ≤ q) (hd : 0 ≤ d)
    (hl : baseGap (1/N) y a + q*tailGap y a + 7*d ≤ 0) :
    height N m A B t-0.000000000001+5.89*d ≤ support N A B y a q := by
  have hm : 0 ≤ m := by linarith only [h.multiplier]
  have hB := h.signs.1
  have hA := hB.trans h.signs.2
  have h1 := step hm hA hB hN hy ha hq hq' hh h.tailY h.tailA h.extra ht
  have h2 := complete h.y h.a h.residualY h.residualA (y-A) (a-B)
  have h3 := absorbA ha hu hB h.a
  have h4 := absorbY hy hA hm
  rw [support_eq N y q ha hB h.signs.2]
  unfold coeff at h3
  unfold linearY linearA coefY at h2
  linarith only [h1,h2,h3,h4,mul_nonpos_of_nonneg_of_nonpos hm hl,
    mul_le_mul_of_nonneg_right h.multiplier hd,hd]

end Patterns.Density.Peak
