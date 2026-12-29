import Patterns.AxisFlowTransportRatioBridge

/-!
# Backward ratios for boxes

In these comparisons the number of bounded parts may be zero.
The two-endpoint estimate requires at least two free orders.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem box_ratio_nonneg (hp : 1 ≤ p) (s q t : ℕ) :
    0 ≤ boxRatio p s q t :=
  (power_base hp q).ratio_nn s t

theorem box_ratio_mono (hp : 1 ≤ p) (s q : ℕ) :
    Monotone (boxRatio p s q) :=
  (power_base hp q).ratio_mono s

theorem box_ratio_below (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    boxRatio p s q t < 1 := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hs
  rw [hl,add_comm 1 l]
  exact (power_base hp q).ratio_lt l t

theorem box_ratio_span (hp : 1 ≤ p) (hs : 2 ≤ s) (q t d : ℕ) :
    (s:ℝ)*(boxRatio p s q (t+d)-boxRatio p s q t) ≤
      (d:ℝ)*(1-boxRatio p s q t)*(1-boxRatio p s q (t+d)) := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hs
  rw [hl,add_comm 2 l]
  push_cast
  exact (power_base hp q).ratio_span l t d

theorem box_ratio_added (hp : 1 ≤ p) (hq : q ≤ u) (s t : ℕ) :
    boxRatio p s u t ≤ boxRatio p s q t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hq
  cases t with
  | zero => simp [box_ratio_eval,prior]
  | succ t =>
    have he := (boxes_base hp s q).before (power_base hp d).nn
    rw [power_boxes] at he
    rw [box_ratio_eval,box_ratio_eval,prior,prior,div_le_div_iff₀ (boxes_pos hp _ _ _)
      (boxes_pos hp _ _ _)]
    linarith only [he t (t+1) (by omega)]

end Patterns.Weighted.AxisFlow
