import Patterns.UniformReference

/-!
# Comparing the two linear losses

The factor 104 is an integer choice with 5·104² ≥ 6·8704.
The score and minimum pattern parameter remain independent.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {z : ℝ}

theorem slope {M P p j : ℝ} (hP : 0 < P) (hp : 0 < p) (hM : 0 < M) (hz : 0 ≤ z)
    (hj : 0 < j) (hm : j ≤ M) (h : 104*M^3*P ≤ p) :
    8704*M^5*z/p^2 ≤ 5*(z/P^2)/(6*j) := by
  have hs := pow_le_pow_left₀ (by positivity) h 2
  have ht : 6*j*(8704*M^5*z)*P^2 ≤ 5*z*p^2 := calc
    _ ≤ 6*M*(8704*M^5*z)*P^2 := by gcongr
    _ ≤ 5*z*(104*M^3*P)^2 := by
      linarith only [show 0 ≤ z*M^6*P^2 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  field_simp
  linarith only [ht]

variable {P K J k p : ℕ}

/-- An inclusive exclusion bound, independent of the activity and word length. -/
def bound (P K J : ℕ) : ℕ :=
  max (104*(J+3)^3*P) (32*(J+3)^2 * start K * P^2)

theorem long (hP : 1 ≤ P) (hk : k ≤ J) (hl : bound P K J ≤ p) : 16*(k+3) ≤ p := by
  have hh := (max_le_iff.mp hl).1
  have hi : 16*(k+3) ≤ 104*(J+3)^3 := by
    have he : k+3 ≤ J+3 := by omega
    have hf : J+3 ≤ (J+3)^3 := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < J+3) (by decide : 1 ≤ 3))
    omega
  exact hi.trans ((Nat.le_mul_of_pos_right _ hP).trans hh)

theorem large (hP : 1 ≤ P) (hi : K ≤ k) (hk : k ≤ J) (hz : 0 ≤ z)
    (hl : bound P K J ≤ p) :
    8704*((k:ℝ)+3)^5*z/(p:ℝ)^2 ≤ 5*(z/(P:ℝ)^2)/(6*((firstOddAtLeast K:ℝ)+2)) := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have ht : 104*((k:ℝ)+3)^3*P ≤ p := by
    have he : 104*(k+3)^3*P ≤ p := by
      refine le_trans ?_ (max_le_iff.mp hl).1
      gcongr
    exact_mod_cast he
  have hj : (firstOddAtLeast K:ℝ)+2 ≤ (k:ℝ)+3 := by
    have := Axis.odd_le_succ K
    exact_mod_cast (by omega : firstOddAtLeast K+2 ≤ k+3)
  exact slope hp (lt_of_lt_of_le (by positivity) ht) (by positivity) hz (by positivity) hj ht

theorem small (hP : 1 ≤ P) (hk : k ≤ J) (hz : 0 ≤ z)
    (hl : bound P K J ≤ p) (h : z/(P:ℝ)^2 ≤ start K) :
    32*((k:ℝ)+3)^2*z ≤ p := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  rw [div_le_iff₀ (by positivity)] at h
  have ht : 32*((J:ℝ)+3)^2 * (start K:ℝ) * (P:ℝ)^2 ≤ p := by
    exact_mod_cast (max_le_iff.mp hl).2
  calc
    _ ≤ 32*((J:ℝ)+3)^2*((start K:ℝ)*P^2) := by gcongr
    _ ≤ _ := by linarith only [ht]

end Patterns.Weighted.Uniform
