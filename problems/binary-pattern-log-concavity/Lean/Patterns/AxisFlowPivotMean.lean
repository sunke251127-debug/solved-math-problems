import Patterns.AxisFlowPivotDistortion
import Patterns.AxisFlowTransportEndpointBound

/-!
# A lower bound for the mean of consecutive powers

The first seven powers suffice. In the cubic truncation
subtract the square with its minimum at one third.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SevenMoment

theorem seven_sum (hx : 0 ≤ x) :
    56*x ≤ ∑ i ∈ range 7, (1+x)^i := by
  simp only [sum_range_succ,sum_range_zero]
  rw [← sub_nonneg]
  apply le_trans (show 0 ≤ 35*(x+5/3)*(x-1/3)^2 by positivity)
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem average (hp : 7 ≤ p) (hx : 0 ≤ x) :
    8*p*x ≤ ∑ i ∈ range p, (1+x)^i := by
  induction p, hp using Nat.le_induction with
  | base =>
    push_cast
    linarith only [seven_sum hx]
  | succ p hp ih =>
    have h₁ : 8*x ≤ (1+x)^7 := by
      rw [← sub_nonneg]
      apply le_trans (show 0 ≤ (x-1/2)^2 by positivity)
      rw [← sub_nonneg]
      ring_nf
      positivity
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,h₁.trans (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) hp)]

theorem power (hd : b+d ≤ t) (ht : 0 < t) (p s q : ℕ) :
    (1+(s:ℝ)/t)^d*boxes p s q b ≤ boxes p s q (b+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := fixed_delay (by omega : b+d+1 ≤ t) p s q
    rw [Nat.cast_one,one_mul] at he
    have hy : (1+(s:ℝ)/t)*boxes p s q (b+d) ≤ boxes p s q (b+d+1) := by
      have : 0 < (t:ℝ) := by exact_mod_cast ht
      field_simp
      linarith only [he]
    rw [pow_succ',mul_assoc,show b+d.succ=b+d+1 by omega]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans hy

end SevenMoment

end Patterns.Weighted.AxisFlow
