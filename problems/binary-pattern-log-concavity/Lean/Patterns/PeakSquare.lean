import Patterns.PeakGap

/-!
# Rational supports and their remainders

The formulas use two independent coordinates. The only mixed
remainder of undetermined sign is a single bilinear term.
-/

noncomputable section
namespace Patterns.Density.Peak

variable {x y a b : ℝ}

private theorem reciprocal (hy : 0 < y) (hb : 0 < b) :
    1/y = 1/b - (y-b)/b^2 + (y-b)^2/(y*b^2) := by
  field_simp
  ring

private theorem perspective (hy : 0 < y) (hb : 0 < b) (x a : ℝ) :
    a^2/b + 2*a/b*(x-a) - a^2/b^2*(y-b) ≤ x^2/y := by
  field_simp
  linarith only [sq_nonneg (b*x-a*y)]

theorem inverse_linear (hy : 0 < y) (hb : 0 < b) :
    1/b - (y-b)/b^2 ≤ 1/y := by
  rw [reciprocal hy hb]
  exact le_add_of_nonneg_right (by positivity)

theorem inverse_square (hy : 0 < y) (hb : 0 < b) :
    1/b^2 - 2*(y-b)/b^3 ≤ 1/y^2 := by
  field_simp
  linarith only [mul_nonneg (sq_nonneg (y-b)) (show 0 ≤ 2*y+b by positivity)]

def tailY (A B : ℝ) := 2*(A-2)/B-(B-2)^2/A^2+4/A^2-5
def tailA (A B : ℝ) := 2*(B-2)/A-(A-2)^2/B^2+4/B^2+3

theorem tail_support {A B : ℝ} (hy : 0 < y) (ha : 0 < a) (hA : 0 < A) (hB : 0 < B) :
    tailGap A B + tailY A B*(y-A) + tailA A B*(a-B) -
      4*((y-A)^2/(y*A^2)+(a-B)^2/(a*B^2)) ≤ tailGap y a := by
  unfold tailGap tailY tailA
  have h1 := perspective ha hB (y-2) (A-2)
  have h2 := perspective hy hA (a-2) (B-2)
  have h3 := reciprocal hy hA
  have h4 := reciprocal ha hB
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

def baseY (s A B : ℝ) := -B^2/A^2-4*B/A^3+(2/B-2*B/A^2)*s-1+4/A^2
def baseA (s A B : ℝ) := -2/B^2+2+2*B/A+2/A^2+2*s*(1/A-A/B^2)
def cross (s A B : ℝ) := 2*s/B^2+4/A^3+2*s/A^2

private lemma mixed (hy : 12 ≤ y) (ha : 0 < a) (hb : 0 < b) :
    y/b - y*(a-b)/b^2 + 12*((a-b)^2/(a*b^2)) ≤ y/a := by
  have h1 := congrArg (fun u => y*u) (reciprocal ha hb)
  have h2 := mul_le_mul_of_nonneg_right hy (show 0 ≤ (a-b)^2/(a*b^2) by positivity)
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

theorem base_support {A B s : ℝ} (hy : 12 ≤ y) (ha : 0 < a) (hA : 0 < A)
    (hB : 0 < B) (hs : 0 ≤ s) :
    baseGap s A B + baseY s A B*(y-A) + baseA s A B*(a-B) +
      2*(1+12*s)*((a-B)^2/(a*B^2))-4*((y-A)^2/(y*A^2))-
      cross s A B*(y-A)*(a-B) ≤ baseGap s y a := by
  have hi : 0 < y := by linarith
  unfold baseGap baseY baseA cross
  have h1 := perspective hi hA a B
  have h2 := reciprocal hi hA
  have h3 := reciprocal ha hB
  have h4 := mul_le_mul_of_nonneg_left (mixed hy ha hB) hs
  have h5 := mul_le_mul_of_nonneg_left (inverse_linear hi hA) (mul_nonneg ha.le hs)
  have h6 := mul_le_mul_of_nonneg_left (inverse_square hi hA) ha.le
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 h6 ⊢
  linarith only [h1,h2,h3,h4,h5,h6]

end Patterns.Density.Peak
