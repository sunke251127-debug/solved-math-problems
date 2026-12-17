import Patterns.DimerScaled
import Patterns.WeightedFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact limits at the critical exponent after removal
of the common length degree. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer
local infixr:67 " ⊛ " => convolve

open Filter Topology
variable (w : Family)

theorem capacity_leading :
    Tendsto (fun n : ℕ => (w.capacity n:ℝ)/(n:ℝ)) atTop (𝓝 2) := by
  let C : ℝ := 1-2*w.offset-w.model.degreeShift
  have h := (tendsto_const_nhds (x := (2:ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hq : w.offset ≤ n := by unfold offset; split <;> omega
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [capacity_cast,span,Nat.cast_add,Nat.cast_one,Nat.cast_sub hq]
  dsimp [C]
  field_simp
  ring

theorem capacity_top : Tendsto w.capacity atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_id (α:=ℕ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  change n ≤ w.capacity n
  cases h : w.base <;> cases g : w.start <;>
    simp [capacity,span,model,offset,h,g] <;> omega

theorem binomial_leading (k : ℕ) :
    Tendsto (fun n : ℕ => ((w.capacity n).choose k:ℝ)/(n:ℝ)^k)
      atTop (𝓝 (2^k/(k.factorial:ℝ))) := by
  have h := ((shifted_choose_leading 0 k).comp w.capacity_top).mul (w.capacity_leading.pow k)
  rw [one_div,inv_mul_eq_div] at h
  apply h.congr'
  filter_upwards [w.capacity_top.eventually (eventually_ge_atTop 1)] with n hn
  have hp : (w.capacity n:ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply,Nat.sub_zero,div_pow]
  field_simp

def headMass (k : ℕ) :=
  (mass w.model (k+w.model.rowShift) / ((k+w.model.degreeShift).factorial:ℝ)) /
    (2^k/(k.factorial:ℝ))

theorem headMass_pos (k : ℕ) : 0 < w.headMass k := by
  unfold headMass
  have := mass_pos w.model (k+w.model.rowShift)
  positivity

theorem critical_limit (k : ℕ) :
    Tendsto (fun n : ℕ => w.rescaled 1 n k/(n:ℝ)^w.model.degreeShift)
      atTop (𝓝 (w.headMass k)) := by
  apply ((w.words_leading k).div (w.binomial_leading k) (by positivity)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [rescaled,Real.rpow_one,Pi.div_apply,pow_add]
  field_simp

theorem critical_ratio (k l : ℕ) :
    Tendsto (fun n : ℕ => w.rescaled 1 n l / w.rescaled 1 n k) atTop
      (𝓝 (w.headMass l / w.headMass k)) := by
  apply ((w.critical_limit l).div (w.critical_limit k) (w.headMass_pos k).ne').congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

theorem ratio_growth (hp : 3 ≤ w.a+w.b) {a : ℝ} (ha : a ≤ 1)
    {m n k l : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hkl : k < l)
    (hx : 0 < w.words m k) (hy : 0 < w.words n l) :
    w.rescaled a m l / w.rescaled a m k < w.rescaled a n l / w.rescaled a n k := by
  have hn : 1 ≤ n := by omega
  have hu : 0 < w.words n k := (LongRow.words_support w (by omega) n k hn).2.mpr
    (by have := (LongRow.words_support w (by omega) m k hm).2.mp hx; omega)
  rw [div_lt_div_iff₀ ((w.rescaled_pos hp _ _ _ hm).mpr hx) ((w.rescaled_pos hp _ _ _ hn).mpr hu)]
  rw [mul_comm,mul_comm (w.rescaled a n l)]
  exact (w.rescaled_tp hp ha m n k l hm hmn hkl).2.mpr ⟨hx,hy⟩

theorem eventually_positive (hp : 3 ≤ w.a+w.b) (k : ℕ) :
    ∀ᶠ n in atTop, 0 < w.words n k := by
  filter_upwards [eventually_ge_atTop (2*k+1)] with n hn
  exact (LongRow.words_support w (by omega) n k (by omega)).2.mpr (by split <;> omega)

theorem critical_below (hp : 3 ≤ w.a+w.b) {m k l : ℕ} (hm : 1 ≤ m)
    (hkl : k < l) (hx : 0 < w.words m k) :
    w.rescaled 1 m l / w.rescaled 1 m k < w.headMass l / w.headMass k := by
  obtain ⟨n,hn,hy,hz⟩ := ((eventually_gt_atTop m).and
    ((w.eventually_positive hp l).and (w.eventually_positive hp k))).exists
  apply (w.ratio_growth hp le_rfl hm hn hkl hx hy).trans_le
  apply ge_of_tendsto (w.critical_ratio k l)
  filter_upwards [eventually_gt_atTop n,w.eventually_positive hp l] with j hj hh
  exact (w.ratio_growth hp le_rfl (by omega) hj hkl hz hh).le

theorem critical_sup (hp : 3 ≤ w.a+w.b) {k l : ℕ} (hkl : k < l) (M : ℕ) :
    IsLUB {x : ℝ | ∃ m, 1 ≤ m ∧ M ≤ m ∧ 0 < w.words m k ∧
      x=w.rescaled 1 m l / w.rescaled 1 m k} (w.headMass l / w.headMass k) := by
  constructor
  · rintro _ ⟨m,hm,_,hx,rfl⟩
    exact (w.critical_below hp hm hkl hx).le
  intro y hy
  apply le_of_tendsto (w.critical_ratio k l)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1,w.eventually_positive hp k]
    with m hm hn hx
  exact hy ⟨m,hn,hm,hx,rfl⟩

end Patterns.Weighted.Family
