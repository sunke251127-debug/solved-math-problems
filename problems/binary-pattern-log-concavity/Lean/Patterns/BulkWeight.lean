import Patterns.BulkBalance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Recovering a lower bound for the weight

Every factor is evaluated at the original radius x. Replacing
the finite geometric sum by 1 + mean gives a lower bound.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

variable {p : ℕ} {x z y e : ℝ}

private lemma geometric (p : ℕ) (hx : 0 < x) (h : x < 1) :
    1 - x^p ≤ p * (1-x) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right
      (pow_le_one₀ hx.le h.le (n := p)) (sub_pos.mpr h).le]

theorem truncation (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    x*(1 + mean p x) ≤ words p x := by
  have hd := sub_pos.mpr h
  have he := sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne')
  have ht := mul_le_mul_of_nonneg_left (geometric p hx h) (pow_pos hx p).le
  unfold mean geom words
  field_simp
  linarith only [ht]

theorem activity (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    (1-share p x z^2)*words p x^2 = 4*share p x z^2*z*x^p := by
  have := words_pos hp hx h
  rw [share,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

def factor (y a : ℝ) := a / (y*(y-a)^2)

theorem factor_eq (hy : 0 < y) (he : 0 < e) (he' : e < 1) :
    factor y (tilt y e) = (1-e^2)/(4*e^2*y^2) := by
  have ht := sub_pos.mpr (tilt_range hy he he').2
  unfold factor
  field_simp
  unfold tilt
  field_simp
  ring

theorem power_eq (p : ℕ) (hx : 0 < x) :
    exp (((p:ℝ)-2)*(-log x)) = x^2/x^p := by
  rw [show ((p:ℝ)-2)*(-log x) = ↑(2:ℕ)*log x - p*log x by push_cast; ring]
  rw [exp_sub,exp_nat_mul,exp_nat_mul,exp_log hx]

end Patterns.Density.Barrier
