import CrossingPoint
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A rational root, written in lowest terms, would have denominator
at most two. The positive root is strictly smaller than one half. -/
namespace Hex.Honey.Charge

theorem cross_irrational : Irrational cross := by
  rintro ⟨q,g⟩
  have d : 0<(q.den : ℝ) := by exact_mod_cast q.den_pos
  have h := cross_ok.2
  rw [← g,Rat.cast_def,quintic] at h
  have u : (q.den:ℤ) ∣ 2*q.num^5 := by
    refine ⟨7*(q.den:ℤ)^4-10*q.num*q.den^3-32*q.num^2*q.den^2-
      36*q.num^3*q.den-15*q.num^4,?_⟩
    apply Int.cast_injective (α:=ℝ)
    push_cast
    field_simp at h
    linarith
  have w := Int.natAbs_dvd_natAbs.mpr u
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at w
  have a : q.den ∣ 2 := (q.reduced.symm.pow_right 5).dvd_of_dvd_mul_right w
  have b : (q.den:ℝ)≤2 := by exact_mod_cast Nat.le_of_dvd (by decide) a
  have t := cross_ok.1
  have e : cross<1/2 := cross_band.2.trans (by norm_num)
  rw [← g,Rat.cast_def] at t e
  have p : 0<q.num := by
    have f : (0:ℝ)<q.num := (div_pos_iff_of_pos_right d).mp t
    exact_mod_cast f
  have m : (1:ℝ)≤q.num := by exact_mod_cast (show 1≤q.num by omega)
  have y := (div_lt_iff₀ d).mp e
  linarith

end Hex.Honey.Charge
