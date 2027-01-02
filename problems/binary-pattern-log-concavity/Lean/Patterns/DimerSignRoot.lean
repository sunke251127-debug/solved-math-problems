import Mathlib.Topology.Order.IntermediateValue
import Patterns.DimerSignDerivative
import Patterns.DimerSignRemainder

/-!
# An explicit sign bracket in reciprocal weight

A negative constant and a positive linear term give a
closed interval containing a root. The coefficient signs
place all other positive weights strictly to one side.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Set

variable {n a b : ℕ} {f : ℤ → ℝ} {x y z : ℝ} {p : Frame}

theorem reverse_has_root (hf : ∀ i : ℕ, i < n → 0 ≤ f i)
    (ha : a+1=n) (hp : 0 < f a) (hn : f n < 0) :
    ∃ x : ℝ, 0 < x ∧ reverseAt n f x = 0 := by
  let y := -f n / f a
  have hy : 0 < y := div_pos (neg_pos.mpr hn) hp
  have hu := reverse_lower hf ha hy.le
  have he : f a * y = -f n := by unfold y; field_simp
  rw [he,neg_add_cancel] at hu
  have hl : reverseAt n f 0 < 0 := (reverse_zero n f).trans_lt hn
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hy.le (reverse_continuous n f).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,hu⟩)
  exact ⟨x,hx.1.lt_of_ne (fun he => hl.ne ((congrArg (reverseAt n f) he).trans h)),h⟩

def Frame.reversed (p : Frame) := reverseAt p.r p.coefficient

theorem Frame.reverse_eq (p : Frame) (hz : 0 < z) :
    p.determinant z = z^p.r * p.reversed z⁻¹ := by
  rw [p.polynomial,reverse_eval _ _ hz,Frame.reversed]

theorem Frame.lower_nat (p : Frame) (i : ℕ) (hi : i < p.r) : 0 ≤ p.coefficient i :=
  p.lower (by omega)

theorem Frame.previous (hr : p.r=2*b+1) :
    0 < p.coefficient (↑(2*b:ℕ)) := by
  rw [show ((2*b:ℕ):ℤ)=2*(b:ℤ) by omega]
  exact Frame.odd_positive hr

theorem Frame.reverse_strict (hr : p.r=2*b+1) (hx : 0 ≤ x) (hxy : x < y) :
    p.reversed x < p.reversed y :=
  reverse_lt p.lower_nat hr.symm (Frame.previous hr) hx hxy

theorem Frame.root (hr : p.r=2*b+1) :
    ∃ Z : ℝ, 0 < Z ∧ p.reversed Z⁻¹ = 0 := by
  obtain ⟨x,hx,he⟩ := reverse_has_root p.lower_nat hr.symm (Frame.previous hr)
    (Frame.odd_negative hr)
  refine ⟨x⁻¹,inv_pos.mpr hx,?_⟩
  rw [inv_inv]
  exact he

end Patterns.Weighted.DimerSign
