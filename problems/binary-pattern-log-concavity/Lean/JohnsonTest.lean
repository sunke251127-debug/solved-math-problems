import Patterns

/-! The two proofs are tested through the public import. These positive
sequences have constant and unequal curvature. The bound is attained at 0. -/

noncomputable section
open Patterns.Conv Patterns.Conv.Johnson

private def pois (c : ℝ) (n : ℕ) : ℝ := 1 / (c^n * (n.factorial : ℝ))

private theorem pois_pos {c : ℝ} (h : 0 < c) (n : ℕ) : 0 < pois c n := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  unfold pois
  positivity

private theorem pois_bound {c : ℝ} (h : 0 < c) : Curvature (pois c) c := by
  have ratio (i : ℕ) : backward (pois c) i = c * i := by
    cases i with
    | zero => simp [backward]
    | succ n =>
      rw [backward, pois, pois, pow_succ, Nat.factorial_succ]
      push_cast
      have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      field_simp
  intro i
  rw [ratio, ratio, Nat.cast_succ]
  linarith

example : Curvature (convolve (pois 2) (pois 3)) (6/5) := by
  have u : (0 : ℝ) < 2 := by norm_num
  have v : (0 : ℝ) < 3 := by norm_num
  have H := convolve_curvature (pois_pos u) (pois_pos v) u v (pois_bound u) (pois_bound v)
  norm_num at H ⊢
  exact H

example : backward (convolve (pois 2) (pois 3)) 1 -
    backward (convolve (pois 2) (pois 3)) 0 = 6/5 := by
  norm_num [backward, convolve, Finset.sum_range_succ, pois, Nat.factorial]

example (a b : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (A : Curvature a (1/4)) (B : Curvature b (1/5)) (n : ℕ) :
    1/9 ≤ convolve a b (n+1) / convolve a b (n+2) -
      convolve a b n / convolve a b (n+1) := by
  have H := curvature_via_monotonicity ha hb (by norm_num) (by norm_num) A B (n+1)
  norm_num [backward] at H ⊢
  exact H
