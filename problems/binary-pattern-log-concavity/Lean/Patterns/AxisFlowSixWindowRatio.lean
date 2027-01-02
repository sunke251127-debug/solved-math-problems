import Patterns.AxisFlowPackSixLong

/-!
# A share bound from a coefficient ratio

The reciprocal powers count all the terms of the last gate. The level identity
closes the induction after that share has been estimated.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem share_of_ratio (hp : 1 ≤ p) (hx : 0 < x) (hy : y ≤ 1)
    (hh : (p:ℝ) ≤ (1-y)*(∑ i ∈ range p, (x⁻¹)^(p-1-i)))
    (hr : boxRatio p s q t ≤ x) : y ≤ windowShare p s q t := by
  by_cases ht : p-1 ≤ t
  · have he : (∑ i ∈ range p, (x⁻¹)^(p-1-i))*boxes p s q (t-(p-1)) ≤
        boxes p s (q+1) t := by
      rw [sum_mul,boxes,gate_eval]
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [if_pos (by omega : i ≤ t),inv_pow,inv_mul_le_iff₀ (pow_pos hx _)]
      have h := box_ratio_power hp s q (by omega : t-(p-1)+(p-1-i) ≤ t)
      rw [show t-(p-1)+(p-1-i)=t-i by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (box_ratio_nonneg hp _ _ _) hr _) (boxes_nn _ _ _ _))
    have hm := window_share_mul hp s q t
    rw [hitLag,if_pos ht] at hm
    apply le_of_mul_le_mul_right _ (boxes_pos hp s (q+1) t)
    linarith only [hm,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_right hh (boxes_nn p s q (t-(p-1)))]
  simpa [windowShare,hitLag,ht] using hy

theorem ratio_level (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    (windowLevel p s q (t-1)+t)*boxRatio p s q t=t := by
  have hb : (1-boxRatio p s q t)*boxes p s q t = boxes p (s-1) q t := by
    simpa only [Nat.sub_add_cancel hs] using box_loss_mul hp (s-1) q t
  apply mul_right_cancel₀ (boxes_pos hp s q t).ne'
  linarith only [window_level_fraction hp hs q t,
    congrArg (fun u => (windowLevel p s q (t-1)+t)*u) hb]

theorem ratio_of_share (hp : 1 ≤ p) (hs : 1 ≤ s) (hx : 0 ≤ x)
    (ht : (1-x)*t ≤ x*((s:ℝ)+q*y)) (hh : y ≤ windowShare p s (q-1) (t-1)) :
    boxRatio p s q t ≤ x := by
  have hl : (s:ℝ)+q*y ≤ windowLevel p s q (t-1) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  have hpos := window_level_pos hp hs q (t-1)
  apply le_of_mul_le_mul_left _ (show 0 < windowLevel p s q (t-1)+t by positivity)
  linarith only [ht,ratio_level hp hs q t,mul_le_mul_of_nonneg_left hl hx]

end SixWindow

end Patterns.Weighted.AxisFlow
