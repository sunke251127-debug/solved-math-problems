import Patterns.BulkScale
import Patterns.BulkExponential

/-!
# Replacing the truncated mean by a geometric radius

Write Y = p(1-x) and y = p/(1+mean). The difference is
Y²/(x^(-p)-1-Y). A dip forces Y to be large.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

def radius (p : ℕ) (x : ℝ) := (p:ℝ)*(1-x)

variable {p : ℕ} {x z : ℝ}

theorem omission (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    (scale p x - radius p x)*(1-x^p-radius p x*x^p) = radius p x ^ 2 * x^p := by
  have hm : 0 < 1 + mean p x := by linarith [mean_nonneg hp hx h]
  have hr : 1 - x^p - radius p x*x^p = (1 + mean p x)*(1-x)*(1-x^p) := by
    have := sub_pos.mpr h
    have := sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne')
    unfold mean geom radius
    field_simp
    ring
  have ht : scale p x * (1-x^p-radius p x*x^p) = radius p x * (1-x^p) := by
    rw [hr,scale,radius]
    field_simp
  rw [sub_mul,ht]
  ring

theorem power_bound (p : ℕ) (hx : 0 < x) : exp (radius p x)*x^p ≤ 1 := by
  have hi := pow_le_pow_left₀ hx.le
    (show x ≤ exp (x-1) by linarith only [add_one_le_exp (x-1)]) p
  apply le_trans (mul_le_mul_of_nonneg_left hi (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,show radius p x + p*(x-1) = 0 by unfold radius; ring,exp_zero]

private lemma improve (hp : 0 < p) (hx : 0 < x) (h : x < 1) {c : ℝ} (hc : 0 < c)
    (hc' : 1+radius p x+c*radius p x^2 ≤ exp (radius p x)) :
    scale p x - radius p x ≤ 1/c := by
  have hy : 0 < radius p x := mul_pos (by positivity) (sub_pos.mpr h)
  have hb := (mul_le_mul_of_nonneg_right hc' (pow_pos hx p).le).trans (power_bound p hx)
  have hi : c*(radius p x ^ 2*x^p) ≤ 1-x^p-radius p x*x^p := by linarith only [hb]
  rw [le_div_iff₀ hc]
  by_contra! ht
  have hh : 0 < scale p x - radius p x := pos_of_mul_pos_left (by linarith) hc.le
  linarith only [mul_lt_mul_of_pos_right ht (show 0 < radius p x ^ 2*x^p by positivity),
    mul_le_mul_of_nonneg_left hi hh.le,omission hp hx h]

theorem close (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) : scale p x - radius p x ≤ 1/450 ∧
        11.65 + 26*(1/p) ≤ radius p x := by
  have hy : 0 < radius p x := mul_pos (by positivity) (sub_pos.mpr h)
  have hl := scale_lower hp hx h hz hd
  have hs : 0 < 1/(p:ℝ) := by positivity
  have h1 := improve hp hx h (c := 1/2) (by norm_num)
    (by linarith only [exp_two_terms hy.le])
  have h2 := improve hp hx h (by norm_num : (0:ℝ) < 90) (exp_nine (by linarith))
  have h3 := improve hp hx h (by norm_num : (0:ℝ) < 450) (exp_eleven (by linarith))
  exact ⟨h3,by linarith⟩

end Patterns.Density.Barrier
