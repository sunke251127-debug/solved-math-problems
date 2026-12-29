import Patterns.AxisFlowPackBernstein

/-!
# Real comparison certified by five integer checks

The packing variable is nonnegative. The second
variable independently ranges over the unit interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

variable {x : ℝ} {w n : ℕ}

theorem Agrees.certified {p : Cubic Pair} {q : Cubic ℝ} (h : Agrees x p q)
    (hx : 0 ≤ x) (ht : certify w n p = true) : Nonnegative q := by
  simp only [certify,Bool.and_eq_true] at ht
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := ht
  have h2 : Models x (num 2) 2 := by simpa using models_num x 2
  have h3 : Models x (num 3) 3 := by simpa using models_num x 3
  have h4 : Models x (num 4) 4 := by simpa using models_num x 4
  have h6 : Models x (num 6) 6 := by simpa using models_num x 6
  exact ⟨h.zero.nonneg hx h₀,
    ((h4.mul h.zero).add h.one).nonneg hx h₁,
    (((h6.mul h.zero).add (h3.mul h.one)).add h.two).nonneg hx h₂,
    ((((h4.mul h.zero).add (h3.mul h.one)).add (h2.mul h.two)).add h.three).nonneg hx h₃,
    (((h.zero.add h.one).add h.two).add h.three).nonneg hx h₄⟩

end Packed
end Patterns.Weighted.AxisFlow
