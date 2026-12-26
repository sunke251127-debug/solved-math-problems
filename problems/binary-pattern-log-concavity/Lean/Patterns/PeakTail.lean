import Patterns.PeakPower

/-! The same bound on x^(p-1) controls both the value of x^p
and the error of replacing it by its value at the trial radius. -/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

variable {p : ℕ} {x r A : ℝ}

theorem tiny (hp : 37 ≤ p) (hx : 0 < x) (hy : 12 ≤ radius p x)
    (ht : edge p^(p-1) ≤ 0.000003) :
    x^p ≤ 0.000003 :=
  ((pow_le_pow_left₀ hx.le (le_edge hp hy) _).trans
    (pow_le_pow_of_le_one (edge_mem hp).1.le (edge_mem hp).2.le (Nat.sub_le p 1))).trans ht

private lemma one_side (_hp : 37 ≤ p) (hx : 0 < x) (hr : 0 < r)
    (hu : x ≤ r) (hb : r ≤ edge p) (ht : edge p^(p-1) ≤ 0.000003) :
    r^p-x^p ≤ 0.000003*((p:ℝ)*(r-x)) := by
  have hl := (pow_le_pow_left₀ hr.le hb _).trans ht
  have hn : 0 ≤ (p:ℝ)*(r-x) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu)
  linarith only [power_line p hx.le hr.le,mul_le_mul_of_nonneg_right hl hn]

theorem nearby (hp : 37 ≤ p) (hx : 0 < x) (hy : 12 ≤ radius p x)
    (hr : 0 < r) (hA : A = radius p r) (ha : 12 ≤ A)
    (ht : edge p^(p-1) ≤ 0.000003) :
    |x^p-r^p| ≤ 0.000003*|radius p x-A| := by
  have hd : radius p x-A = (p:ℝ)*(r-x) := by rw [hA]; unfold radius; ring
  rw [hd]
  rcases le_total x r with hu|hu
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx.le hu _)),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hu)), neg_sub]
    exact one_side hp hx hr hu (le_edge hp (hA ▸ ha)) ht
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hu _)),
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p) (sub_nonpos.mpr hu))]
  linarith only [one_side hp hr hx hu (le_edge hp hy) ht]

theorem at_anchor (hp : 37 ≤ p) (hx : 0 < x) (hr : 0 < r) (hA : A = radius p r) :
    r^p - r^p/r*(radius p x-A) ≤ x^p := by
  have he : r^p/r = r^(p-1) := by
    rw [div_eq_iff hr.ne',← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [he,hA]
  unfold radius
  linarith only [power_line p hx.le hr.le]

end Patterns.Density.Peak
