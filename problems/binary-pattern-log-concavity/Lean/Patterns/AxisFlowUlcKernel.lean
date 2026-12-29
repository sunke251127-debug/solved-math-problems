import Patterns.AxisFlowUlcSquare

/-!
# Log-concavity at index zero

Shift both factors by one to use the kernel
product theorem, then remove one of those shifts.
This allows a positive constant coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem prior_product (f g : Coeffs) (t : ℕ) :
    (prior f ⊛ g) (t+1) = (f ⊛ g) t := by
  rw [convolve,sum_range_succ']
  simp only [prior,zero_mul,add_zero,Nat.add_sub_add_right,convolve]

theorem prior_tail (f g : Coeffs) :
    prior (f ⊛ g) = Length.tail (prior f ⊛ prior g) 1 := by
  ext t
  cases t with
  | zero => rfl
  | succ t =>
    rw [Length.tail,if_neg (by omega : t+1 ≠ 0),prior_product,
      Length.comm f (prior g),prior_product,Length.comm g f,prior]

theorem HitBase.product (h : HitBase f) (h' : HitBase g) : HitBase (f ⊛ g) := by
  constructor
  · simpa [convolve] using mul_pos h.pos h'.pos
  rw [prior_tail]
  exact (h.kernel.product h'.kernel).tail 1

theorem reservoir_base : HitBase reservoir := by
  have he : prior reservoir = unitPart := by
    ext i
    cases i <;> simp [prior,reservoir,unitPart]
  refine ⟨zero_lt_one,?_⟩
  rw [he]
  exact unit_kernel

theorem HitBase.smooth (h : HitBase f) (s : ℕ) : HitBase (hitPile f s) := by
  induction s with
  | zero =>
    have he : boxes 1 0 0 = reservoir := by ext i; simp [boxes,reservoir]
    rw [hitPile,he]
    exact h.product reservoir_base
  | succ s ih =>
    rw [pile_prefix]
    exact reservoir_base.product ih

end Patterns.Weighted.AxisFlow
