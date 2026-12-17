import Patterns.DimerOnset

/-! The critical normalization does not extend to order three.
The first weight at which the displayed minor fails is explicit. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer
local infixr:67 " ⊛ " => convolve

theorem third_negative (w : Family) (hb : w.base=true) (hu : w.start=false)
    {p : ℕ} (hp : w.a+w.b=p) (hq : 3 ≤ p) :
    w.third p < 0 ↔ 7 ≤ p ∨ p=6 ∧ 28/87 < w.z := by
  have he : (3:ℝ) ≤ p := by exact_mod_cast hq
  have hv : 0 < (p:ℝ)*(p-2)*(p+1) := by
    have : 0 < (p:ℝ)-2 := by linarith
    positivity
  have hs : 0 < 720*(2*(p:ℝ)-1)*(2*p+1)*(2*p+3) := by
    have : 0 < 2*(p:ℝ)-1 := by linarith
    positivity
  rw [third_eq w hb hu hp hq,div_lt_iff₀ hs,zero_mul,neg_mul,neg_mul,neg_mul,
    neg_lt_zero,mul_pos_iff_of_pos_left hv,onsetFactor]
  by_cases ht : 7 ≤ p
  · have hg : (7:ℝ) ≤ p := by exact_mod_cast ht
    have hh : 0 < 2*(p:ℝ)^2-11*p-9 := by nlinarith
    have hy : 0 < 24*(p:ℝ)^2-42*p-90 := by nlinarith
    have := w.hz
    exact iff_of_true (by positivity) (Or.inl ht)
  have hx := w.hz'
  interval_cases p <;> norm_num
  · linarith
  · linarith
  constructor <;> intro h <;> linarith

end Patterns.Weighted.Family
