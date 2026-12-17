import Patterns.RunRatio
import Patterns.RunMarginal

/-! Strict log-concavity of the normalized diagonal for N ≥ 2 p s (s+1).
The boundary weight may be any real number in [0,1]. -/

noncomputable section
namespace Patterns.Weighted.RunProcess
variable (w : RunProcess)

private theorem cancel (a b c x y z u t v : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (ht : 0 < t) (hv : 0 < v)
    (h : (u*(a/x))*(((t+1)*t*u*v^2)*(c/z)) < (t*u*v*(b/y))^2) :
    y^2*(t+1)*(a*c) < t*x*z*b^2 := by
  field_simp at h
  linarith only [h]

theorem long_size (j s : ℕ) (hj : j ≤ s+1) :
    (j+2)*w.p+(s+2) ≤ 2*w.p*(s+1)*(s+2) := by
  have h := Nat.mul_le_mul_right w.p (show j+2 ≤ s+3 by omega)
  have hm := Nat.mul_le_mul_left s w.hp
  have ht : 0 ≤ s^2*w.p := Nat.zero_le _
  nlinarith [w.hp]

theorem long_zone (n j s : ℕ) (hj : j ≤ s+1)
    (hn : 2*w.p*(s+1)*(s+2) ≤ n) :
    w.Zone (n:ℝ)⁻¹ (j+1) (s+1) := by
  have h : 4*w.p ≤ n := by
    have hh := w.hp
    nlinarith [Nat.zero_le (s*w.p), Nat.zero_le (s^2*w.p)]
  have hpos : 0 < (n:ℝ) := by
    exact_mod_cast (show 0 < n by have := w.hp; omega)
  refine ⟨by positivity, by omega, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hpos, one_mul, ← Nat.cast_succ]
    exact_mod_cast hn
  · rw [← div_eq_mul_inv, div_le_iff₀ hpos, one_mul]
    exact_mod_cast h

theorem row_strict (n j s : ℕ) (hj : j ≤ s+1) (hs : s ≤ j+1)
    (hn : 2*w.p*(s+1)*(s+2) ≤ n) :
    mass w.m (j+1)^2 * (((s+1:ℕ):ℝ)+1) *
      (row w.m w.p s n j 0 * row w.m w.p (s+2) n (j+2) 0) <
    ((s+1:ℕ):ℝ) * mass w.m j * mass w.m (j+2) * row w.m w.p (s+1) n (j+1) 0 ^ 2 := by
  have hmax := (w.long_size j s hj).trans hn
  have hp : 0 < n := by omega
  have hh := (w.long_zone n j s hj hn).strict hs
  rw [w.normalized n j s hp (by nlinarith),
    w.normalized n (j+2) (s+2) hp hmax,
    w.normalized n (j+1) (s+1) hp (by nlinarith)] at hh
  have hu : 0 < (s.factorial:ℝ) * (n:ℝ)⁻¹^s := by
    have hf : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
    positivity
  have hv : 0 < (n:ℝ)⁻¹ := by positivity
  apply cancel _ _ _ _ _ _ _ _ _ (mass_pos _ _) (mass_pos _ _) (mass_pos _ _)
    hu (by positivity) hv
  rw [Nat.factorial_succ (s+1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_succ (s+1), pow_succ _ (s+1), pow_succ _ s] at hh
  convert hh using 1 <;> ring

end Patterns.Weighted.RunProcess
