import Patterns.AxisFlowSepGap

/-!
# A separated length criterion for the first cutoff

A comparison of all lengths at distance at least two excludes the
center from equality or failure at the first cutoff. No weight bound is imposed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem apart_floor {c : Center} (hp : 4 ≤ c.p) (hk : 4 ≤ c.k) (hz : 0 ≤ z)
    (h : ApartRows (c.atWeight z hz).model c.p) (hi : 0 < c.row z c.k) :
    -(z/8) ≤ c.gap z := by
  have hh := apart_gap (by omega : 3 ≤ c.p) hz h hi
  have hp' : (4:ℝ) ≤ c.p := by exact_mod_cast hp
  have hk' : (4:ℝ) ≤ c.k := by exact_mod_cast hk
  have hf : 10 ≤ factor c.p := by unfold factor; linarith
  have hu : 32*((c.k:ℝ)+1) ≤ (c.k:ℝ)^2*factor c.p := by
    have hv := mul_le_mul_of_nonneg_left hf (sq_nonneg (c.k:ℝ))
    nlinarith [sq_nonneg ((c.k:ℝ)-4)]
  apply le_of_mul_le_mul_left _ (show 0 < (c.k:ℝ)^2*factor c.p by linarith)
  linarith only [hh,mul_le_mul_of_nonneg_right hu hz]

theorem first_apart_strict {c : Center} (hz : 0 ≤ z)
    (h : ApartRows (c.atWeight z hz).model c.p) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := by
  by_contra! hg
  obtain ⟨hp,he⟩ := AxisBand.first_past hz hi hg
  have hu := (AxisBand.past_bounds hp he).1
  have hf : c.fits 1 1 := ⟨c.hp,c.hk⟩
  have hk := ScoreThree.four_le le_rfl le_rfl (AxisBand.first_cap hz) hf hi hg
  linarith only [hu,hg,AxisBand.reference_one z,apart_floor hp hk hz h hi]

end Patterns.Weighted.AxisFlow
