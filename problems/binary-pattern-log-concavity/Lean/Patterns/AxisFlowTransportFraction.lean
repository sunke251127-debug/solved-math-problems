import Patterns.AxisFlowTransportFree

/-!
# The preceding coefficient as a fraction of the current one

The shifted ratio estimates apply after convolution with the
bounded factors. The complement of the ratio removes exactly one
free coordinate, including at length zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def boxRatio (p s q t : ℕ) : ℝ :=
  pileRatio (hitPower p q) s t

theorem box_ratio_eval (p s q t : ℕ) :
    boxRatio p s q t = prior (boxes p s q) t / boxes p s q t := by
  simp only [boxRatio,pileRatio,power_pile]

theorem box_ratio_mul (hp : 1 ≤ p) (s q t : ℕ) :
    boxRatio p s q t * boxes p s q t = prior (boxes p s q) t := by
  rw [box_ratio_eval,div_mul_cancel₀ _ (boxes_pos hp _ _ _).ne']

theorem box_loss_mul (hp : 1 ≤ p) (s q t : ℕ) :
    (1-boxRatio p (s+1) q t)*boxes p (s+1) q t = boxes p s q t := by
  have he := (power_base hp q).ratio_loss s t
  simp only [power_pile] at he
  exact he

theorem box_ratio_free (hp : 1 ≤ p) (s q t : ℕ) :
    boxRatio p (s+1) q t ≤ boxRatio p s (q+1) t := by
  rw [box_ratio_eval,box_ratio_eval]
  cases t with
  | zero => simp [prior]
  | succ t =>
    rw [prior,prior,div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]
    have he := boxes_replace_one hp s q t (t+1) (by omega)
    linarith only [he]

theorem box_advance (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    (s:ℝ)*(1-boxRatio p (s+1) (q+1) t) ≤
      ((s:ℝ)+2)*(1-boxRatio p s q (t+2)) := by
  have he := (power_base hp q).advance hs 2 t
  push_cast at he
  unfold boxRatio
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (box_ratio_free hp (s+1) q t) 1) (Nat.cast_nonneg s)) he

end Patterns.Weighted.AxisFlow
