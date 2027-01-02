import Patterns.AxisFlowTransportMoment

/-!
# Bounding the last term by the whole window

Reflect the p summands of the bounded part. The linear
increase from the last endpoint to a reflected pair has a
constant total displacement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem fixed_delay (hb : b+d ≤ t) (p s q : ℕ) :
    ((t:ℝ)+d*s)*boxes p s q b ≤ (t:ℝ)*boxes p s q (b+d) := by
  have he : (b:ℝ)+d ≤ t := by exact_mod_cast hb
  have hm := boxes_increasing p s q (Nat.le_add_right b d)
  linarith only [delay_le p s q b d,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hm)]

theorem endpoint_pair (hp : 1 ≤ p) (ht : p-1 ≤ t) (hi : i < p) (s q : ℕ) :
    (2*(t:ℝ)+((p:ℝ)-1)*s)*boxes p s q (t-(p-1)) ≤
      (t:ℝ)*(boxes p s q (t-i)+boxes p s q (t-(p-1-i))) := by
  have hl := fixed_delay (by omega : t-(p-1)+(p-1-i) ≤ t) p s q
  have hr := fixed_delay (by omega : t-(p-1)+i ≤ t) p s q
  rw [show t-(p-1)+(p-1-i)=t-i by omega,Nat.cast_sub (by omega : i ≤ p-1),
    Nat.cast_sub hp,Nat.cast_one] at hl
  rw [show t-(p-1)+i=t-(p-1-i) by omega] at hr
  linarith only [hl,hr]

theorem endpoint_bound (hp : 1 ≤ p) (s q t : ℕ) :
    (p:ℝ)*(2*(t:ℝ)+((p:ℝ)-1)*s)*hitLag (p-1) (boxes p s q) t ≤
      2*(t:ℝ)*boxes p s (q+1) t := by
  by_cases ht : p-1 ≤ t
  · rw [hitLag,if_pos ht,boxes,gate_eval,mul_sum,mul_assoc (p:ℝ)]
    have he (x : ℝ) : (p:ℝ)*x = ∑ _i ∈ range p, x := by rw [sum_const,card_range,nsmul_eq_mul]
    rw [he]
    apply reflection_le
    intro i hi
    have hi' := mem_range.mp hi
    simp only [if_pos (by omega : i ≤ t),if_pos (by omega : p-1-i ≤ t)]
    linarith only [endpoint_pair hp ht hi' s q]
  rw [hitLag,if_neg ht,mul_zero]
  exact mul_nonneg (by positivity) (boxes_nn _ _ _ _)

end Patterns.Weighted.AxisFlow
