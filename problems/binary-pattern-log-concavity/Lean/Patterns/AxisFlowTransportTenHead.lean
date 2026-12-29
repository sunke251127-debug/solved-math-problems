import Patterns.AxisFlowTransportTenLength

/-!
# Payment for a short product at width ten

For a residual length at most 8d the two length factors are
bounded by 16d and 17d. The remaining multiplier is at most
thirteen tenths when the residual length is at most fifteen.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ten_head (hs : 4 ≤ s) (q : ℕ) (ht : t ≤ 15) :
    rateHead 10 s q t ≤ 13/10*(((s:ℝ)+q-1)*(s+q)) := by
  have ht' : (t:ℝ) ≤ 15 := by exact_mod_cast ht
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hh : (t:ℝ)/(10*((s:ℝ)+1)) ≤ 3/10 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht',hs']
  have hn : 0 ≤ (s:ℝ)+q-1 := by linarith only [hs',Nat.cast_nonneg (α:=ℝ) q]
  unfold rateHead
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hn (show 0 ≤ (s:ℝ)+q by positivity))]

theorem ten_head_product (hs : 4 ≤ s) (q : ℕ) (ht : t ≤ 15) (hd : 1 ≤ d) (hw : t ≤ 8*d) :
    rateHead 10 s q t*((t:ℝ)+8*d)*((t:ℝ)+8*d+1) ≤
      11/12*400*(((s:ℝ)+q-1)*(s+q))*(d:ℝ)^2 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hw' : (t:ℝ) ≤ 8*d := by exact_mod_cast hw
  have hh := mul_le_mul (by linarith : (t:ℝ)+8*d ≤ 16*(d:ℝ))
    (by linarith : (t:ℝ)+8*d+1 ≤ 17*(d:ℝ)) (by positivity) (by positivity)
  have hn : 0 ≤ (s:ℝ)+q-1 := by
    linarith only [show (4:ℝ) ≤ s by exact_mod_cast hs,Nat.cast_nonneg (α:=ℝ) q]
  have he := mul_le_mul (ten_head hs q ht) hh (by positivity) (by positivity)
  linarith only [he,show 0 ≤ ((s:ℝ)+q-1)*(s+q)*(d:ℝ)^2 by positivity]

end Patterns.Weighted.AxisFlow
