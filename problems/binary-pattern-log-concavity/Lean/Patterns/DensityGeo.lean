import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mean and variance of a truncated geometric law in the length variable. -/

noncomputable section
namespace Patterns.Density

def geom (x : ℝ) : ℝ := x / (1-x)
def mean (p : ℕ) (x : ℝ) : ℝ := geom x - p * geom (x^p)
def variance (p : ℕ) (x : ℝ) : ℝ :=
  geom x * (1 + geom x) - (p:ℝ)^2 * geom (x^p) * (1 + geom (x^p))

variable {x : ℝ} {p : ℕ}

theorem geom_pos (hx : 0 < x) (h : x < 1) : 0 < geom x :=
  div_pos hx (sub_pos.mpr h)

theorem mean_le_geom (hp : 0 < p) (hx : 0 < x) (h : x < 1) : mean p x ≤ geom x :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
    (geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le h hp.ne')).le)

private lemma sum_bound (n : ℕ) (hx : 0 < x) :
    (n:ℝ)*x^n*(1-x) ≤ x*(1-x^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : 0 ≤ (n:ℝ)*x^n*(1-x)^2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    linarith

theorem mean_nonneg (hp : 0 < p) (hx : 0 < x) (h : x < 1) : 0 ≤ mean p x := by
  have hd := sub_pos.mpr h
  have he := sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne')
  unfold mean geom
  rw [sub_nonneg]
  field_simp
  nlinarith [sum_bound p hx]

private lemma pow_bound (n : ℕ) (hx : 0 < x) :
    x^n * (1 + (n:ℝ)*(1-x)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : 0 ≤ ((n:ℝ)+1)*x^n*(1-x)^2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    linarith

private lemma midpoint_sum (n : ℕ) (hx : 0 < x) (h : x < 1) :
    0 ≤ ((n:ℝ)-1) - (n+1:ℝ)*x + (n+1:ℝ)*x^n - ((n:ℝ)-1)*x^n*x := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have ht := mul_nonneg (sub_pos.mpr h).le (sub_nonneg.mpr (pow_bound n hx))
    rw [pow_succ, Nat.cast_succ]
    linarith

theorem mean_midpoint (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    2 * mean p x ≤ (p:ℝ) - 1 := by
  have hd := sub_pos.mpr h
  have he := sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne')
  unfold mean geom
  field_simp
  linarith [midpoint_sum p hx h]

theorem variance_le (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    variance p x ≤ mean p x * (1 + mean p x) := by
  have ht := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p)
    (geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le h hp.ne')).le)
      (sub_nonneg.mpr (mean_midpoint hp hx h))
  unfold mean at ht
  unfold variance mean
  linarith

end Patterns.Density
