import Patterns.AxisPressureShifted
import Patterns.AxisPressureCutoff

/-!
# A reusable trial-radius certificate

All arithmetic involving the first length is isolated in a
single inequality. The radius is chosen anew at every weight
and length, always with monomer fraction 7/8.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Set

variable {p B : ℕ} {c u z : ℝ}

theorem radius_test (hB : 55 ≤ B) (hp : B ≤ p) (hc : 8 ≤ c) (hc' : c ≤ 15)
    (hu : 0 < u) (hr : 15 ≤ 196*u*c^2 * radius B c ^ (B-2))
    (hz : u*(p:ℝ)^2 ≤ z) : 0 ≤ test p z (radius p c) := by
  obtain ⟨hx,h⟩ := radius_mem (hB.trans hp) hc hc'
  have hw : (1-radius p c^p)^2 ≤ 1 := by
    have h₀ := pow_le_one₀ hx.le h.le (n:=p)
    linarith only [pow_nonneg hx.le p,mul_nonneg (pow_nonneg hx.le p)
      (sub_nonneg.mpr h₀)]
  have he : (p:ℝ)^2*(1-radius p c)^2 = c^2 := by
    have h₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
    unfold radius
    field_simp
    <;> ring
  have ht := mul_le_mul_of_nonneg_right hz (sq_nonneg (1-radius p c))
  rw [mul_assoc,he] at ht
  have hl := mul_le_mul ht (radius_lower hB hp hc hc')
    (pow_nonneg (radius_mem hB hc hc').1.le _) ((by positivity : 0 ≤ u*c^2).trans ht)
  unfold test
  linarith only [hl,hr,hw]

theorem radius_root (hB : 55 ≤ B) (hp : B ≤ p) (hc : 8 ≤ c) (hc' : c ≤ 15)
    (hu : 0 < u) (hr : 15 ≤ 196*u*c^2 * radius B c ^ (B-2))
    (hz : u*(p:ℝ)^2 ≤ z) :
    ∃ x, 0 < x ∧ x ≤ radius p c ∧ test p z x = 0 := by
  have ht : test p z 0 < 0 := by
    norm_num [test,zero_pow (show p-2 ≠ 0 by omega),zero_pow (show p ≠ 0 by omega)]
  have hh : Continuous (test p z) := by
    unfold test
    fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (radius_mem (hB.trans hp) hc hc').1.le
    hh.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨ht.le,radius_test hB hp hc hc' hu hr hz⟩)
  exact ⟨x,hx.1.lt_of_ne (fun h => ht.ne ((congrArg (test p z) h).trans he)),hx.2,he⟩

end Patterns.Weighted.AxisPressure
