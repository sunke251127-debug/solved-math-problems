import Patterns.AxisFlowTransportTen

/-!
# Five remaining widths at the first cutoff

At width ten a possible tie would need weight above 45/28,
which already contradicts the linear bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem first_ten_strict (hp : c.p=10)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z := by
  by_contra! hh
  have hw := (AxisBand.first_past hz hi hh).2
  rw [AxisBand.past,hp] at hw
  push_cast at hw
  have hf : c.fits 1 1 := ⟨c.hp,c.hk⟩
  have hk := ScoreThree.four_le le_rfl le_rfl (AxisBand.first_cap hz) hf hi hh
  linarith only [hw,ten_gap hp hk hz hi,hh,AxisBand.reference_one z]

theorem first_five_widths_iff (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 9 → FirstCheck c z → reference 1 1 z ≤ c.gap z := by
  rw [first_six_widths_iff hz]
  constructor
  · exact fun h c hp hu => h c hp (by omega)
  intro cTest c hp hc h
  rcases le_or_gt c.p 9 with hu|hu
  · exact cTest c hp hu h
  have hk := h.score
  have hi := ((c.three_iff hz (by omega)).mp h.supported).2.1
  exact (first_ten_strict (by omega) hz hi).le

end Patterns.Weighted.AxisFlow
