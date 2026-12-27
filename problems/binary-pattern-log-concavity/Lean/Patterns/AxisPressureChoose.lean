import Patterns.AxisPressureTrial
import Patterns.DensityRoot

/-!
# Choose the monomer fraction exactly

The score-weight condition z ≥ 2000 p² ensures that the
monomer fraction reaches 7/8 before the trial radius. Clear
the common factor x² before applying the intermediate value
theorem so that zero is not a spurious root.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Set

variable {p : ℕ} {x z : ℝ}

def test (p : ℕ) (z x : ℝ) :=
  196*z*x^(p-2)*(1-x)^2 - 15*(1-x^p)^2

theorem trial_test (hp : 55 ≤ p) (hz : 2000*(p:ℝ)^2 ≤ z) :
    0 ≤ test p z (trial p) := by
  obtain ⟨hx,h⟩ := trial_range hp
  have ht : (1:ℝ)/4600000 ≤ trial p^(p-2) :=
    (trial_lower hp).trans (pow_le_pow_of_le_one hx.le h.le (by omega))
  have hw : (1-trial p^p)^2 ≤ 1 := by
    have h₀ := pow_le_one₀ hx.le h.le (n:=p)
    nlinarith only [h₀,pow_nonneg hx.le p,mul_nonneg (pow_nonneg hx.le p)
      (sub_nonneg.mpr h₀)]
  have hh : (p:ℝ)^2*(1-trial p)^2 = (40/3)^2 := by
    have h₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
    unfold trial
    field_simp
    <;> ring
  have hl := mul_le_mul (mul_le_mul_of_nonneg_right hz (sq_nonneg (1-trial p))) ht
    (by norm_num) (mul_nonneg ((by positivity : 0 ≤ 2000*(p:ℝ)^2).trans hz) (sq_nonneg _))
  rw [mul_assoc (2000:ℝ),hh] at hl
  unfold test
  linarith only [hl,hw]

theorem test_root (hp : 55 ≤ p) (hz : 2000*(p:ℝ)^2 ≤ z) :
    ∃ x, 0 < x ∧ x ≤ trial p ∧ test p z x = 0 := by
  have ht : test p z 0 < 0 := by
    norm_num [test,zero_pow (show p-2 ≠ 0 by omega),zero_pow (show p ≠ 0 by omega)]
  have hc : Continuous (test p z) := by
    unfold test
    fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (trial_range hp).1.le hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨ht.le,trial_test hp hz⟩)
  exact ⟨x,hx.1.lt_of_ne (fun h => ht.ne ((congrArg (test p z) h).trans he)),hx.2,he⟩

theorem exact_share (hp : 55 ≤ p) (hz : 0 < z) (hx : 0 < x) (h : x < 1)
    (he : test p z x = 0) : share p x z = 7/8 := by
  have hw := words_pos (show 0 < p by omega) hx h
  have hd : 0 < gap p z x := gap_pos hx hz
  have hu : 196*z*x^p = 15*words p x^2 := by
    unfold words
    have ht := sub_pos.mpr h
    rw [div_pow,← mul_div_assoc,eq_div_iff (by positivity)]
    unfold test at he
    conv_lhs => rw [show x^p=x^(p-2)*x^2 by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ p)]]
    linarith only [congrArg (fun a : ℝ => a*x^2) he]
  have hd' : gap p z x ^ 2 = words p x ^ 2 + 4*z*x^p := Real.sq_sqrt (by positivity)
  change words p x / gap p z x = 7/8
  rw [div_eq_div_iff hd.ne' (by norm_num)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  linarith only [hu,hd']

end Patterns.Weighted.AxisPressure
