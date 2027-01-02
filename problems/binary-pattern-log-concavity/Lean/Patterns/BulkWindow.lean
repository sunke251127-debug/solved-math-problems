import Patterns.BulkBarrier

/-!
# The lower envelope over integer pattern sizes

The explicit bound has its minimum over positive integers at 51.
This concerns the lower bound, not the exact critical activity.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

variable {p q : ℝ}

private lemma compare (hp : 0 < p) (hq : 0 < q)
    (he : 2*(p/q-1) + correction (1/p) ≤ correction (1/q)) : bound p ≤ bound q := by
  have ht := pow_le_pow_left₀ (by positivity)
    (show p/q ≤ exp (p/q-1) by linarith only [add_one_le_exp (p/q-1)]) 2
  rw [div_pow,← exp_nat_mul,Nat.cast_ofNat] at ht
  have h1 := (div_le_iff₀ (sq_pos_of_pos hq)).mp ht
  unfold bound
  calc
    _ ≤ 72*(exp (2*(p/q-1))*q^2)*exp (correction (1/p)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (exp_pos _).le
    _ = 72*q^2 * exp (2*(p/q-1)+correction (1/p)) := by rw [exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)

theorem monotone (hp : 51 ≤ p) (hpq : p ≤ q) : bound p ≤ bound q := by
  have hp' : 0 < p := by linarith
  have hq : 0 < q := by linarith
  apply compare hp' hq
  have ht : 0 ≤ 2*p^2-70*p-1600 := by nlinarith
  have hc : 0 ≤ (2*p^2-70*p-800)*q-800*p := by
    linarith only [mul_nonneg ht hq.le,hpq]
  unfold correction
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hpq) hc]

theorem decreasing (hq : 0 < q) (h : q ≤ p) (hp : p ≤ 50) :
    bound p ≤ bound q := by
  have hi := hq.trans_le h
  apply compare hi hq
  have ht : 0 ≤ 70*p+1600-2*p^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*p+30 by positivity)]
  have hc : 0 ≤ (70*p+800-2*p^2)*q+800*p := by
    linarith only [mul_nonneg ht hq.le,h]
  unfold correction
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h) hc]

theorem below_fifty (hq : 0 < q) (hq' : q ≤ 50) : bound 50 ≤ bound q :=
  decreasing hq hq' le_rfl

theorem middle : bound 51 ≤ bound 50 := by
  have ht : (51:ℝ)^2 ≤ 50^2 * exp (correction (1/50) - correction (1/51)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (exp_two_terms (by norm_num [correction])) (by norm_num))
    norm_num [correction]
  have h1 := mul_le_mul_of_nonneg_right ht (exp_pos (correction (1/51))).le
  rw [mul_assoc,← exp_add,sub_add_cancel] at h1
  unfold bound
  linarith only [h1]

def window (P : ℕ) := bound (max 51 (P:ℝ))

theorem window_le {P p : ℕ} (hp : 0 < p) (hP : P ≤ p) : window P ≤ bound p := by
  unfold window
  have hh : (P:ℝ) ≤ p := by exact_mod_cast hP
  rcases lt_or_ge p 51 with hb|hb
  · have ht : (p:ℝ) ≤ 50 := by exact_mod_cast (show p ≤ 50 by omega)
    rw [max_eq_left (by linarith : (P:ℝ) ≤ 51)]
    exact middle.trans (below_fifty (by positivity) ht)
  exact monotone (le_max_left _ _) (max_le (by exact_mod_cast hb) hh)

end Patterns.Density.Barrier
