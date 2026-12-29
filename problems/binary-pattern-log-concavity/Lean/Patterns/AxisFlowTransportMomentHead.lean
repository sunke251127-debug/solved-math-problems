import Patterns.AxisFlowTransportMomentLarge

/-!
# Two small factors at the short end

Keep the width factor outside the rate numerator.
Below fourteen the length product is at most 25/4 times
the squared width offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem moment_head (hp : 11 ≤ p) (hs : 4 ≤ s) (q : ℕ) (ht : t ≤ 13) :
    rateHead p s q t ≤ 5/4*(((s:ℝ)+q-1)*(s+q)) := by
  have ht' : (t:ℝ) ≤ 13 := by exact_mod_cast ht
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 < (p:ℝ) := by linarith
  have hh : (t:ℝ)/((p:ℝ)*(s+1)) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht',mul_le_mul hp' (by linarith : 5 ≤ (s:ℝ)+1) (by norm_num) hx.le]
  have hn : 0 ≤ (s:ℝ)+q-1 := by linarith only [hs',Nat.cast_nonneg (α:=ℝ) q]
  unfold rateHead
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hn (show 0 ≤ (s:ℝ)+q by positivity))]

theorem moment_length (hp : 11 ≤ p) (ht : t ≤ 13) :
    ((t:ℝ)+((p:ℝ)-2))*((t:ℝ)+((p:ℝ)-2)+1) ≤ 25/4*((p:ℝ)-2)^2 := by
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp
  have ht' : (t:ℝ) ≤ 13 := by exact_mod_cast ht
  have hh : 0 < (p:ℝ)-2 := by linarith
  have hu := mul_le_mul (by linarith : (t:ℝ)+((p:ℝ)-2) ≤ (p:ℝ)-2+13)
    (by linarith : (t:ℝ)+((p:ℝ)-2)+1 ≤ (p:ℝ)-2+14) (by positivity) (by positivity)
  linarith only [hu,hp',sq_nonneg ((p:ℝ)-11)]

end Patterns.Weighted.AxisFlow
