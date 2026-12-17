import Patterns.DimerLimits

/-! For every fixed pair of scores and every tail of lengths
the exponent threshold is exactly one. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer
local infixr:67 " ⊛ " => convolve

open Filter Topology
variable (w : Family)

theorem binomial_ratio_top {k l : ℕ} (hkl : k < l) :
    Tendsto (fun n : ℕ => ((w.capacity n).choose l:ℝ)/((w.capacity n).choose k:ℝ))
      atTop atTop := by
  have h := (w.binomial_leading l).div (w.binomial_leading k) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(l-k)) atTop atTop :=
    (tendsto_pow_atTop (by omega : l-k ≠ 0)).comp tendsto_natCast_atTop_atTop
  apply (h.pos_mul_atTop (by positivity) ht).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply,pow_sub₀ _ hn' hkl.le]
  field_simp

private theorem reduce_power {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u v a : ℝ) :
    (u/x/(v/y))*(x/y)^(1-a) = (u/x^a)/(v/y^a) := by
  rw [Real.rpow_sub (div_pos hx hy),Real.rpow_one,Real.div_rpow hx.le hy.le]
  have ha := Real.rpow_pos_of_pos hx a
  have hb := Real.rpow_pos_of_pos hy a
  field_simp

theorem scale_change (k l : ℕ) (a : ℝ) :
    (fun n => w.rescaled 1 n l/w.rescaled 1 n k *
      (((w.capacity n).choose l:ℝ)/((w.capacity n).choose k:ℝ))^(1-a))
    =ᶠ[atTop] (fun n => w.rescaled a n l/w.rescaled a n k) := by
  filter_upwards [w.capacity_top.eventually (eventually_ge_atTop (l+k))] with n hn
  simp only [rescaled,Real.rpow_one]
  apply reduce_power
  · exact_mod_cast Nat.choose_pos (by omega : l ≤ w.capacity n)
  · exact_mod_cast Nat.choose_pos (by omega : k ≤ w.capacity n)

theorem below_critical {k l : ℕ} (hkl : k < l) {a : ℝ} (ha : a < 1) :
    Tendsto (fun n => w.rescaled a n l/w.rescaled a n k) atTop atTop := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp (w.binomial_ratio_top hkl)
  exact ((w.critical_ratio k l).pos_mul_atTop
    (div_pos (w.headMass_pos l) (w.headMass_pos k)) ht).congr' (w.scale_change k l a)

theorem above_critical {k l : ℕ} (hkl : k < l) {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n => w.rescaled a n l/w.rescaled a n k) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp (w.binomial_ratio_top hkl)
  rw [neg_sub] at ht
  have h := (w.critical_ratio k l).mul ht
  rw [mul_zero] at h
  exact h.congr' (w.scale_change k l a)

theorem reversed_tail (hp : 3 ≤ w.a+w.b) {m k l : ℕ} (hm : 1 ≤ m) (hkl : k < l)
    (hy : 0 < w.words m l) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n in atTop, m < n ∧
      w.rescaled a m k*w.rescaled a n l < w.rescaled a n k*w.rescaled a m l := by
  have hx := (LongRow.words_support w (by omega) m k hm).2.mpr
    (by have := (LongRow.words_support w (by omega) m l hm).2.mp hy; omega)
  have ht := (w.rescaled_pos hp a _ _ hm).mpr hx
  have hu := (w.rescaled_pos hp a _ _ hm).mpr hy
  filter_upwards [eventually_gt_atTop m,w.eventually_positive hp k,
    (w.above_critical hkl ha).eventually_lt_const (div_pos hu ht)] with n hn hv hh
  rw [div_lt_div_iff₀ ((w.rescaled_pos hp a _ _ (by omega)).mpr hv) ht] at hh
  exact ⟨hn,by rwa [mul_comm,mul_comm (w.rescaled a n k)]⟩

theorem exponent_iff (hp : 3 ≤ w.a+w.b) {k l : ℕ} (hkl : k < l) (M : ℕ) (a : ℝ) :
    (∀ m n, 1 ≤ m → M ≤ m → m < n →
      w.rescaled a n k*w.rescaled a m l ≤ w.rescaled a m k*w.rescaled a n l) ↔ a ≤ 1 := by
  constructor
  · intro h
    by_contra! ha
    obtain ⟨m,hm,hn,hy⟩ := ((eventually_ge_atTop 1).and
      ((eventually_ge_atTop M).and (w.eventually_positive hp l))).exists
    obtain ⟨n,hg,hr⟩ := (w.reversed_tail hp hm hkl hy ha).exists
    exact hr.not_ge (h m n hm hn hg)
  exact fun ha m n hm _ hmn => (w.rescaled_tp hp ha m n k l hm hmn hkl).1

end Patterns.Weighted.Family
