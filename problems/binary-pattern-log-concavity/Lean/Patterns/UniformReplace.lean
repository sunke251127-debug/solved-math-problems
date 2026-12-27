import Patterns.UniformDegree

/-!
# Paying for a marked dimer with short shifts

Two ordinary steps suffice to compare to the row before deletion.
Three ordinary steps and a Pascal sum reach the next diagonal entry.
Only shifts with total cost at most p are used in either comparison.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {Z : ℝ} (m : Model Z) {p t : ℕ}

theorem two_shifts (h : 2*t ≤ p) (s n r a : ℕ) :
    (t:ℝ)^2 * row m p s n r (a+p) ≤ row m p s n (r+2) a := by
  have ht : t ≤ p := by omega
  calc
    _ ≤ (t:ℝ)^2 * row m p s n r (a+t+t) :=
      mul_le_mul_of_nonneg_left (anti m p s n r (by omega)) (sq_nonneg _)
    _ = (t:ℝ) * (t * row m p s n r (a+t+t)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (step_lower m ht s n r (a+t))
      (Nat.cast_nonneg t)).trans (step_lower m ht s n (r+1) a)

theorem four_shifts (h : 4*t ≤ p) (s n r a : ℕ) :
    (t:ℝ)^4 * row m p s n r (a+p) ≤ row m p (s+1) n (r+3) a := by
  have ht : t ≤ p := by omega
  have h₁ := rectangle m ht s n r (a+t+t) t
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg t)).trans
    (step_lower m ht (s+1) n (r+1) (a+t))
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t)).trans
    (step_lower m ht (s+1) n (r+2) a)
  calc
    _ ≤ (t:ℝ)^4 * row m p s n r (a+t+t+t+t) :=
      mul_le_mul_of_nonneg_left (anti m p s n r (by omega)) (by positivity)
    _ ≤ _ := by linarith only [h₃]

theorem pair (hp : 4 ≤ p) (s n r a : ℕ) :
    (p:ℝ)^2 * row m p s n r (a+p) ≤ 16 * row m p s n (r+2) a := by
  have ht : (p:ℝ) ≤ 4*↑(p/2:ℕ) := by exact_mod_cast (by omega : p ≤ 4*(p/2))
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
    (nonnegative m p s n r (a+p))
  linarith only [hh,two_shifts m (by omega : 2*(p/2) ≤ p) s n r a]

theorem quartet (hp : 8 ≤ p) (s n r a : ℕ) :
    (p:ℝ)^4 * row m p s n r (a+p) ≤ 4096 * row m p (s+1) n (r+3) a := by
  have ht : (p:ℝ) ≤ 8*↑(p/4:ℕ) := by exact_mod_cast (by omega : p ≤ 8*(p/4))
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 4)
    (nonnegative m p s n r (a+p))
  linarith only [hh,four_shifts m (by omega : 4*(p/4) ≤ p) s n r a]

end Patterns.Weighted.Uniform
