import Patterns.AxisFlowTransportMiddle

/-!
# The first cutoff at large actual width

Past the region with regular kernels, the exact threshold at width
fifteen is 35/16. This is enough to use the gap estimate even at that width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem large_past (hp : 15 ≤ p) (he : AxisBand.past p z) : 35/16 < z := by
  have hx : (15:ℝ) ≤ p := by exact_mod_cast hp
  unfold AxisBand.past at he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*((p:ℝ)-3) by linarith)
  linarith only [he,hx,sq_nonneg ((p:ℝ)-15)]

theorem first_large_strict (hp : 15 ≤ c.p) (hk : 16 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z := by
  by_contra! hh
  have hw := large_past hp (AxisBand.first_past hz hi hh).2
  have hx : (15:ℝ) ≤ c.p := by exact_mod_cast hp
  have he : 200/((c.p:ℝ)-1)^2 ≤ 50/49 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < (c.p:ℝ)-1))]
    linarith only [hx,sq_nonneg ((c.p:ℝ)-15)]
  linarith only [mul_le_mul_of_nonneg_right he hz,hw,large_pair_gap hp hk hz hi,
    hh,AxisBand.reference_one z]

theorem first_middle_strict (hp : 7 ≤ c.p) (hk : 75 ≤ c.k)
    (hz : 30002 < z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z := by
  have hh := middle_pair_gap hp hk (by linarith : 0 ≤ z) hi
  linarith only [hh,hz,AxisBand.reference_one z]

end Patterns.Weighted.AxisFlow
