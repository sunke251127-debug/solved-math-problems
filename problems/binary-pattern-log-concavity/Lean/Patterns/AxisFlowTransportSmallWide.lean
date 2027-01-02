import Patterns.AxisFlowTransportSmallReverse

/-!
# All scores from four at sufficiently large width

The two estimates are uniform in the length and activity.
This removes the unbounded range of widths at the first cutoff,
including the twelve scores below the previous threshold.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem small_wide_hits (hp : 24 ≤ c.p) (hk : 4 ≤ c.k)
    (ha : 0 ≤ A) (he : 512 ≤ A*((c.p:ℝ)-1)^2) : OffHits c A 0 := by
  have hs := (slot_range c).2.1
  exact off_of_certificates (by omega) hk ha le_rfl (Or.inr (by linarith only [he]))
    (small_forward hp hs hk ha he)
    (small_reverse (by omega) (by omega) ha (by linarith only [he]) _)

theorem small_wide_gap (hp : 24 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(512/((c.p:ℝ)-1)^2*z) ≤ c.gap z := by
  have hp' : (24:ℝ) ≤ c.p := by exact_mod_cast hp
  have hh : 0 < (c.p:ℝ)-1 := by linarith only [hp']
  have ha : 0 ≤ 512/((c.p:ℝ)-1)^2 := by positivity
  have he : (512:ℝ) ≤ 512/((c.p:ℝ)-1)^2*((c.p:ℝ)-1)^2 := by
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
  simpa only [zero_div,add_zero] using (small_wide_hits hp hk ha he).gap ha le_rfl hz hi

theorem first_wide_strict (hp : 24 ≤ c.p)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z := by
  by_contra! hh
  have hw := large_past (by omega : 15 ≤ c.p) (AxisBand.first_past hz hi hh).2
  have hf : c.fits 1 1 := ⟨c.hp,c.hk⟩
  have hk := ScoreThree.four_le le_rfl le_rfl (AxisBand.first_cap hz) hf hi hh
  have hp' : (24:ℝ) ≤ c.p := by exact_mod_cast hp
  have he : 512 ≤ (1:ℝ)*((c.p:ℝ)-1)^2 := by linarith only [hp',sq_nonneg ((c.p:ℝ)-24)]
  have hg := (small_wide_hits hp hk zero_le_one he).gap zero_le_one le_rfl hz hi
  linarith only [hw,hg,hh,AxisBand.reference_one z]

theorem first_widths_iff (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 23 → FirstCheck c z → reference 1 1 z ≤ c.gap z := by
  rw [first_five_iff hz]
  constructor
  · exact fun h c hp _ => h c hp
  intro cTest c hp hc
  rcases le_or_gt c.p 23 with hu|hu
  · exact cTest c hp hu hc
  have hk := hc.score
  have hi := ((c.three_iff hz (by omega)).mp hc.supported).2.1
  exact (first_wide_strict (by omega) hz hi).le

end Patterns.Weighted.AxisFlow
