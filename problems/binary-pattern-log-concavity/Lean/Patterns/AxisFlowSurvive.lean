import Patterns.AxisFlowOrdinary

/-!
# All positions for one additional ordinary tile

The marked positions yield b equal lower bounds in addition
to the original residual count. This also covers the case
of a first slot with no ordinary displacement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ}

theorem survive (m : Model Z) (p c b j n : ℕ) :
    m.z^b*(tiles m p (c+2*b) (j+1) (n-b*p) +
      b*ordinary m p (c+2*b) j (n-b*p)) ≤ tiles m p c (j+1+2*b) n := by
  induction b generalizing c n with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ 2 b,← Nat.add_assoc (j+1),show c+(2*b+2)=c+2+2*b by omega,
      Nat.succ_mul b p,show n-(b*p+p)=n-p-b*p by omega,Nat.cast_succ,recurrence,
      show j+1+2*b+1=j+2*(b+1) by omega]
    have ht := retain_many m p c (b+1) j n
    rw [Nat.mul_succ 2 b,show c+(2*b+2)=c+2+2*b by omega,Nat.succ_mul b p,
      show n-(b*p+p)=n-p-b*p by omega] at ht
    rw [Nat.mul_succ 2 b]
    rw [pow_succ'] at ht ⊢
    linarith only [ht,mul_le_mul_of_nonneg_left (ih (c+2) (n-p)) m.hz]

theorem ordinary_lower (m : Model Z) (p c b j n : ℕ) :
    m.z^b*((b:ℝ)+1)*ordinary m p (c+2*b) j (n-b*p) ≤ tiles m p c (j+1+2*b) n := by
  apply le_trans _ (survive m p c b j n)
  have hh : ordinary m p (c+2*b) j (n-b*p) ≤ tiles m p (c+2*b) (j+1) (n-b*p) :=
    with_step m p _ j _
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg m.hz b)]

end Patterns.Weighted.AxisFlow
