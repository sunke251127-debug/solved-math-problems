import Patterns.AxisFlowBiPad

/-!
# How an inward-increasing symmetric factor preserves signs

After pairing a,b with b,a, the coefficient is a signed entry of
the first series times a difference of two entries of the second.
Both factors change sign together.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem Balanced.pair (hs : Balanced S) (hf : Good F) (hi : i ≤ j) (a b : ℕ) :
    0 ≤ entry F a b*back S i j a b + entry F b a*back S i j b a := by
  rw [hf.skew a b,neg_mul,← sub_eq_add_neg,← mul_sub]
  rcases lt_trichotomy a b with h|h|h
  · exact mul_nonneg (hf.pos a b h) (sub_nonneg.mpr (hs.back_order hi h.le))
  · subst b
    rw [sub_self,mul_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (by rw [hf.skew b a]; exact neg_nonpos.mpr (hf.pos b a h))
    (sub_nonpos.mpr (hs.back_order hi h.le))

theorem Balanced.stable (hs : Balanced S) : Stable S := by
  intro F hf
  constructor
  · intro i j
    rw [entry_mul,entry_mul,sum_comm,← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b _
    rw [hf.skew a b,hs.symm,neg_mul]
  intro i j hij
  rw [entry_square F S hij.le le_rfl]
  have hh : 0 ≤ ∑ a ∈ range (j+1), ∑ b ∈ range (j+1),
      (entry F a b*back S i j a b + entry F b a*back S i j b a) :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => hs.pair hf hij.le a b
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f:=fun a b => entry F b a*back S i j b a)] at hh
  linarith only [hh]

theorem stable_diagonal (hf : Kernel f) : Stable (diagonal f) := by
  apply Balanced.stable
  constructor
  · intro i j
    rw [entry_diagonal,entry_diagonal,mul_comm]
  · intro i j
    rw [entry_diagonal]
    exact mul_nonneg (hf.nn _) (hf.nn _)
  intro i j d hij
  rw [entry_diagonal,entry_diagonal]
  exact hf.cross i j d hij

end Bi

end Patterns.Weighted.AxisFlow
