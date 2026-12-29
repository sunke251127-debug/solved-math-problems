import Patterns.AxisFlowPackRing

/-!
# Soundness of the integer certificate

Both digit bounds and both support bounds are part
of the check. No information from a search program
is assumed by the real inequality.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

variable {x u v : ℝ} {a b : Pair} {w n : ℕ}

def accepts (w n : ℕ) (a : Pair) : Bool :=
  (((decide (a.pos 1 < 2^w) && decide (a.neg 1 < 2^w)) &&
    decide (a.pos (base w) < (base w)^n)) && decide (a.neg (base w) < (base w)^n)) &&
  check w n (a.pos (base w)) (a.neg (base w))

theorem Models.nonneg (ha : Models x a u) (hx : 0 ≤ x)
    (ht : accepts w n a = true) : 0 ≤ u := by
  obtain ⟨p,q,hp,hq,rfl⟩ := ha
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,← hp,← hq] at ht
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := ht
  exact sub_nonneg.mpr (real_comparison hx h₁ h₂ h₃ h₄ h₅)

theorem models_linear (x : ℝ) (a b : ℕ) :
    Models x (affine a b 1) ((a:ℝ)+b*x) := by
  simpa only [pow_one] using models_affine x a b 1

end Packed
end Patterns.Weighted.AxisFlow
