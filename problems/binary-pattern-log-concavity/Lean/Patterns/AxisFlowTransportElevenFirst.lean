import Patterns.AxisFlowTransportEleven

/-!
# Six remaining widths at the first cutoff

Above the ordinary window the weight exceeds 55/32 from
width eleven. This leaves a strict margin over the reference
with slope fifteen sixteenths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem eleven_past (hp : 11 ≤ p) (he : AxisBand.past p z) : 55/32 < z := by
  have hx : (11:ℝ) ≤ p := by exact_mod_cast hp
  unfold AxisBand.past at he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*((p:ℝ)-3) by linarith)
  linarith only [he,hx,sq_nonneg ((p:ℝ)-11)]

theorem first_eleven_strict (hp : 11 ≤ c.p)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z := by
  by_contra! hh
  have hw := eleven_past hp (AxisBand.first_past hz hi hh).2
  have hf : c.fits 1 1 := ⟨c.hp,c.hk⟩
  have hk := ScoreThree.four_le le_rfl le_rfl (AxisBand.first_cap hz) hf hi hh
  linarith only [hw,eleven_gap hp hk hz hi,hh,AxisBand.reference_one z]

theorem first_six_widths_iff (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 10 → FirstCheck c z → reference 1 1 z ≤ c.gap z := by
  rw [first_widths_iff hz]
  constructor
  · exact fun h c hp hu => h c hp (by omega)
  intro cTest c hp _ hc
  rcases le_or_gt c.p 10 with hu|hu
  · exact cTest c hp hu hc
  have hk := hc.score
  have hi := ((c.three_iff hz (by omega)).mp hc.supported).2.1
  exact (first_eleven_strict (by omega) hz hi).le

end Patterns.Weighted.AxisFlow
