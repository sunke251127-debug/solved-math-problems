import Patterns.AxisFlowHitFirst
import Patterns.LengthConverse

/-!
# Convolving a binomial column with an initial row

A pile of order s has s+1 free coordinates.
The preceding order is obtained by subtracting
two adjacent entries. Only positivity at zero
is needed for the first estimates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitPile (f : Coeffs) (s : ℕ) := f ⊛ boxes 1 s 0

structure HitBase (f : Coeffs) : Prop where
  pos : 0 < f 0
  kernel : Kernel (prior f)

theorem HitBase.nn (h : HitBase f) (i : ℕ) : 0 ≤ f i := h.kernel.nn (i+1)

theorem pile_pos (hf : ∀ i, 0 ≤ f i) (h : 0 < f 0) (s t : ℕ) :
    0 < hitPile f s t := by
  unfold hitPile convolve
  apply sum_pos' (fun i _ => mul_nonneg (hf i) (boxes_nn _ _ _ _))
  exact ⟨0,mem_range.mpr (by omega),mul_pos h (boxes_pos le_rfl _ _ _)⟩

theorem HitBase.pile (h : HitBase f) (s t : ℕ) : 0 < hitPile f s t :=
  pile_pos h.nn h.pos s t

theorem pile_prefix (f : Coeffs) (s : ℕ) :
    hitPile f (s+1) = reservoir ⊛ hitPile f s := by
  rw [hitPile,boxes_sum,Length.swap,hitPile]

theorem pile_prior (f : Coeffs) (s t : ℕ) :
    prior (hitPile f (s+1)) t + hitPile f s t = hitPile f (s+1) t := by
  rw [pile_prefix]
  cases t with
  | zero => simp [prior,prefix_eval]
  | succ t => rw [prior,prefix_eval,prefix_eval,sum_range_succ _ (t+1)]

theorem pile_step (s t : ℕ) :
    ((s:ℝ)+1)*boxes 1 (s+1) 0 t = ((t:ℝ)+s+1)*boxes 1 s 0 t := by
  obtain ⟨hl,hu⟩ := prefix_bounds 1 s 0 t
  simp only [Nat.cast_zero,add_zero] at hl
  exact le_antisymm hu hl

end Patterns.Weighted.AxisFlow
