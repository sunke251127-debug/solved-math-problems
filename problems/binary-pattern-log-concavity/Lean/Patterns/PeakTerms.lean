import Patterns.PeakSquare
import Patterns.PeakSupport

/-!
# The trial point and its supporting quadratic

A and B denote proposed values of y and a. Nothing here assumes
that the trial point is feasible or solves a stationary equation.
-/

noncomputable section
namespace Patterns.Density.Peak

def logY (N A B : ℝ) := -(1/A)-2/(A-B)+(N-2)/(N-A)
def logA (A B : ℝ) := 1/B+2/(A-B)
def gain (N : ℝ) := (N-2)/(4*N^2)
def extra (m A B : ℝ) := m*tailGap A B-2.00001
def height (N m A B t : ℝ) := m*baseGap (1/N) A B + t*extra m A B
def linearY (N m A B t r : ℝ) :=
  logY N A B + m*baseY (1/N) A B + t*m*tailY A B - extra m A B*(t/r)
def linearA (N m A B t : ℝ) :=
  logA A B + m*baseA (1/N) A B + t*m*tailA A B
def coeff (N m B : ℝ) := 2*m*(1+12*(1/N))-B-4*m*0.000003
def coefY (N m A : ℝ) := gain N-4*m*1.000003/(12*A^2)-m*0.000003*25
def coefA (N m B : ℝ) := coeff N m B/(2*B^2)
def coefMix (N m A B : ℝ) := m*(cross (1/N) A B + 0.000003*200)

variable {N A B y a : ℝ}

private lemma angle_eq (ha : 0 < a) (hB : 0 < B) (hA : B < A) (y : ℝ) :
    angle A B y a =
      (-(1/A)-2/(A-B))*(y-A) + logA A B*(a-B) - B*((a-B)^2/(a*B^2)) := by
  have hi := hB.trans hA
  have ht := sub_pos.mpr hA
  unfold angle logA
  field_simp
  ring

theorem support_eq (N y q : ℝ) (ha : 0 < a) (hB : 0 < B) (hA : B < A) :
    support N A B y a q = logY N A B*(y-A) + logA A B*(a-B) +
      gain N*(y-A)^2 - B*((a-B)^2/(a*B^2)) - 2.00001*q := by
  rw [support,angle_eq ha hB hA]
  unfold lift logY gain
  ring

theorem absorbY {m : ℝ} (hy : 12 ≤ y) (hA : 0 < A) (hm : 0 ≤ m) :
    4*m*1.000003*((y-A)^2/(y*A^2)) ≤
      4*m*1.000003/(12*A^2)*(y-A)^2 := by
  have ht := div_le_div_of_nonneg_left (sq_nonneg (y-A)) (by positivity)
    (mul_le_mul_of_nonneg_right hy (sq_nonneg A))
  convert mul_le_mul_of_nonneg_left ht
    (show (0:ℝ) ≤ 4*m*1.000003 by positivity) using 1
  ring

theorem absorbA {m : ℝ} (ha : 0 < a) (hu : a ≤ 2) (hB : 0 < B)
    (hc : 1.05 ≤ coefA N m B) :
    coefA N m B*(a-B)^2 ≤ coeff N m B*((a-B)^2/(a*B^2)) := by
  unfold coefA at *
  have hi : 0 ≤ coeff N m B := by
    rw [le_div_iff₀ (by positivity)] at hc
    exact (show (0:ℝ) ≤ 1.05*(2*B^2) by positivity).trans hc
  have ht := div_le_div_of_nonneg_left (sq_nonneg (a-B)) (by positivity)
    (mul_le_mul_of_nonneg_right hu (sq_nonneg B))
  convert mul_le_mul_of_nonneg_left ht hi using 1
  ring

end Patterns.Density.Peak
