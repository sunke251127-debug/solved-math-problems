import Patterns.ScoreThreeSign

/-!
# The unique activity threshold at each eligible length

The argument uses just continuity, the scaled comparison and a
one-sided growth bound. A zero fifth coefficient is harmless.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Set

variable (d : Track) {x y z t : ℝ}

theorem at_zero (hx : 0 ≤ x) : 0 < d.poly x 0 := by
  simpa using d.remainder hx (le_refl 0)

theorem input_pos (hx : 0 ≤ x) (hz : 0 ≤ z) (h : d.poly x z ≤ 0) : 0 < z :=
  hz.lt_of_ne (fun he => by rw [← he] at h; exact (d.at_zero hx).not_ge h)

theorem lead_neg (hx : 0 ≤ x) (hz : 0 ≤ z) (h : d.poly x z ≤ 0) : d.lead x < 0 := by
  by_contra! hu
  have hr := sub_pos.mp (d.remainder hx hz)
  exact h.not_gt ((mul_nonneg hu (pow_nonneg hz _)).trans_lt hr)

theorem later (hx : 0 ≤ x) (hz : 0 ≤ z) (h : d.poly x z ≤ 0) (hy : z < y) :
    d.poly x y < 0 := by
  have hs := d.input_pos hx hz h
  have hv := sub_pos.mp (d.scaled hx hs (sub_pos.mpr hy))
  rw [add_sub_cancel] at hv
  exact neg_of_mul_neg_left (hv.trans_le
    (mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (hz.trans hy.le) _))) (by positivity)

theorem negative (hx : 0 ≤ x) (h : d.lead x < 0) : ∃ y, 0 < y ∧ d.poly x y < 0 := by
  have hu : 0 < d.poly x 1 - d.lead x := by simpa using d.remainder hx zero_le_one
  let t := (d.poly x 1 - d.lead x)/(-d.lead x)
  have ht : 0 < t := div_pos hu (neg_pos.mpr h)
  have he : d.poly x 1 + t*d.lead x = d.lead x := by
    unfold t
    field_simp [h.ne]
    ring
  have hv := d.estimate hx ht.le
  rw [he] at hv
  exact ⟨_,by positivity,hv.trans_lt (mul_neg_of_neg_of_pos h (by positivity))⟩

theorem root (hx : 0 ≤ x) (h : d.lead x < 0) : ∃! r, 0 < r ∧ d.poly x r = 0 := by
  obtain ⟨y,hy,hl⟩ := d.negative hx h
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hy.le (d.poly_cont x).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,(d.at_zero hx).le⟩)
  refine ⟨r,⟨d.input_pos hx hr.1 he.le,he⟩,?_⟩
  rintro u ⟨hu,he'⟩
  exact le_antisymm (not_lt.mp fun hh => (d.later hx hr.1 he.le hh).ne he')
    (not_lt.mp fun hh => (d.later hx hu.le he'.le hh).ne he)

theorem sign (hx : 0 ≤ x) (ht : 0 < t) (he : d.poly x t = 0) (hz : 0 ≤ z) :
    (d.poly x z = 0 ↔ z = t) ∧ (d.poly x z < 0 ↔ t < z) := by
  rcases lt_trichotomy z t with h|h|h
  · have hp : 0 < d.poly x z :=
      lt_of_not_ge fun hn => (d.later hx hz hn h).ne he
    exact ⟨iff_of_false hp.ne' h.ne,iff_of_false hp.not_gt h.not_gt⟩
  · rw [h,he]
    simp
  have hm := d.later hx ht.le he.le h
  exact ⟨iff_of_false hm.ne h.ne',iff_of_true hm h⟩

end Patterns.Weighted.ScoreThree.Track
