import Patterns.AxisFlowTransportTail

/-!
# Keeping the initial triangle of two bounded parts

Restrict both added parts to have sum at most d. For d below the
width, both bounds on those parts are automatic on this triangle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem tail_gate (hf : ∀ i, 0 ≤ f i) (hd : d < p) (t : ℕ) :
    (reservoir ⊛ (fun n => f (t+n))) d ≤ (gate p ⊛ f) (t+d) := by
  rw [convolve,convolve]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show d+1 ≤ t+d+1 by omega))
    (fun i _ _ => mul_nonneg (gate_nn p i) (hf (t+d-i))))
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have hh := mem_range.mp hi
  rw [gate,if_pos (by omega : i < p),show t+d-i=t+(d-i) by omega] <;> rfl

theorem tail_first (hd : d < p) (s q t : ℕ) :
    hitPile (boxTail p s q t) 0 d ≤ boxes p s (q+1) (t+d) := by
  have he : boxes 1 0 0 = reservoir := by funext n; simp [boxes,reservoir]
  rw [hitPile,he,Length.comm,boxes]
  exact tail_gate (boxes_nn p s q) hd t

theorem tail_two (hd : d < p) (s q t : ℕ) :
    hitPile (boxTail p s q t) 1 d ≤ boxes p s (q+2) (t+d) := by
  rw [pile_prefix _ 0,boxes]
  apply le_trans _ (tail_gate (boxes_nn p s (q+1)) hd t)
  rw [prefix_eval,prefix_eval]
  apply sum_le_sum
  intro i hi
  have hh := mem_range.mp hi
  exact tail_first (by omega : i < p) _ _ _

end Patterns.Weighted.AxisFlow
