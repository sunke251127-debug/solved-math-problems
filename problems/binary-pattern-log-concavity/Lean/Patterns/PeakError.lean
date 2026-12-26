import Patterns.PeakTerms

/-! Control the error from varying the coefficient of the omitted power.
The linear terms are evaluated at the trial power t, not at q. -/

noncomputable section
namespace Patterns.Density.Peak

variable {A B a y m N q t r : ℝ}

private lemma variation {d v L c : ℝ} (hh : |q-t| ≤ 0.000003 * |d|) (hL : |L| ≤ c) :
    t*L*v - 0.000003*c * |d| * |v| ≤ q*L*v := by
  have hb : |(q-t)*L*v| ≤ 0.000003 * |d| * c * |v| := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hh hL (abs_nonneg _) (by positivity))
      (abs_nonneg _)
  linarith only [(abs_le.mp hb).1]

theorem tail_error (hy : 0 < y) (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (hq : 0 ≤ q) (hq' : q ≤ 0.000003) (hh : |q-t| ≤ 0.000003 * |y-A|)
    (hL : |tailY A B| ≤ 25) (hM : |tailA A B| ≤ 200) :
    q*tailGap A B + t*tailY A B*(y-A) + t*tailA A B*(a-B)
      - 0.000003*25*(y-A)^2 - 0.000003*200 * |y-A| * |a-B|
      - 4*0.000003*((y-A)^2/(y*A^2)+(a-B)^2/(a*B^2)) ≤ q*tailGap y a := by
  have ht := variation (v := y-A) hh hL
  rw [mul_assoc (0.000003*25:ℝ),← sq,sq_abs] at ht
  have hi : 0 ≤ (y-A)^2/(y*A^2)+(a-B)^2/(a*B^2) := by positivity
  linarith only [ht,variation (v := a-B) hh hM,mul_le_mul_of_nonneg_right hq' hi,
    mul_le_mul_of_nonneg_left (tail_support hy ha hA hB) hq]

theorem step (hm : 0 ≤ m) (hA : 0 < A) (hB : 0 < B) (hN : 0 < N)
    (hy : 12 ≤ y) (ha : 0 < a) (hq : 0 ≤ q) (hq' : q ≤ 0.000003)
    (hh : |q-t| ≤ 0.000003 * |y-A|) (hL : |tailY A B| ≤ 25) (hM : |tailA A B| ≤ 200)
    (he : 0 ≤ extra m A B) (ht : t-t/r*(y-A) ≤ q) :
    height N m A B t +
      (m*baseY (1/N) A B+t*m*tailY A B-extra m A B*(t/r))*(y-A) +
      (m*baseA (1/N) A B+t*m*tailA A B)*(a-B) +
      (2*m*(1+12*(1/N))-4*m*0.000003)*((a-B)^2/(a*B^2)) -
      4*m*1.000003*((y-A)^2/(y*A^2)) -
      m*0.000003*25*(y-A)^2 - coefMix N m A B * |y-A| * |a-B| ≤
      m*(baseGap (1/N) y a + q*tailGap y a) - 2.00001*q := by
  have h1 := mul_le_mul_of_nonneg_left
    (base_support hy ha hA hB (show (0:ℝ) ≤ 1/N by positivity)) hm
  have h2 := mul_le_mul_of_nonneg_left
    (tail_error (by linarith : 0 < y) ha hA hB hq hq' hh hL hM) hm
  have h3 := mul_le_mul_of_nonneg_left ht he
  have hi : 0 ≤ m*cross (1/N) A B := by unfold cross; positivity
  have hu := le_abs_self ((y-A)*(a-B))
  rw [abs_mul] at hu
  unfold height coefMix
  unfold extra at h3 ⊢
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hu hi]

end Patterns.Density.Peak
