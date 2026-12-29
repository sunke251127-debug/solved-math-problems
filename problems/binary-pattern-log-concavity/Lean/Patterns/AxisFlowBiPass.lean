import Patterns.AxisFlowBiCubic

/-!
# Passing from two terms to every cross power

Both sign conditions are closed under addition and stable products.
Induct on the number of factors while allowing extra core powers.
This makes the stable remainder available without a binomial sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

structure ClosedSide (C : Series → Prop) : Prop where
  add : ∀ {F G : Series}, C F → C G → C (F+G)
  mul : ∀ {F S : Series}, C F → Stable S → C (F*S)

theorem closed_good : ClosedSide Good := ⟨Good.add,Good.mul⟩

theorem closed_weak : ClosedSide Weak := ⟨Weak.add,Weak.mul⟩

variable {C : Series → Prop}

theorem ClosedSide.add_stable (hc : ClosedSide C) (hs : Stable S)
    (h : ∀ m : ℕ, C (F*G^m)) (n k : ℕ) : C (F*G^k*(G+S)^n) := by
  induction n generalizing k with
  | zero => rw [pow_zero,mul_one]; exact h _
  | succ n ih =>
    rw [pow_succ (G+S),← mul_assoc,mul_add,
      show F*G^k*(G+S)^n*G=F*G^(k+1)*(G+S)^n by rw [pow_succ]; ring]
    exact hc.add (ih (k+1)) (hc.mul (ih k) hs)

theorem ClosedSide.full (hc : ClosedSide C) (hf : C F)
    (h : ∀ m : ℕ, C (F*firstTwo m)) (n : ℕ) : C (F*mixFactor^n) := by
  have hh (m : ℕ) : C (F*core^m) := by
    cases m with
    | zero => rwa [pow_zero,mul_one]
    | succ m =>
      obtain ⟨S,hs,he⟩ := core_tail m
      have ha := hs 0
      rw [pow_zero,mul_one] at ha
      rw [he,mul_add]
      exact hc.add (h _) (hc.mul hf ha)
  rw [mixFactor_split]
  simpa only [pow_zero,mul_one,core] using hc.add_stable stable_rest hh n 0

theorem ClosedSide.pure (hc : ClosedSide C)
    (h : ∀ m : ℕ, C (F*jump^m)) (n : ℕ) : C (F*mixFactor^n) := by
  have hf := h 0
  rw [pow_zero,mul_one] at hf
  refine hc.full hf ?_ n
  intro m
  rw [firstTwo,mul_add]
  exact hc.add (h _) (hc.mul hf (stable_reserve m))

end Bi

end Patterns.Weighted.AxisFlow
