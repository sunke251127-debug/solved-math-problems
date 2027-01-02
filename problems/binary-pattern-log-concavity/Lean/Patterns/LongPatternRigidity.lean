import Patterns.LongPatternFlat

/-!
# Necessary conditions for an eventually constant column

The value, the first correction and the second correction can all
be read off along the constant sequence. In particular the possible
exception to finite retention of every tie is confined to the
critical column at its own root with zero second correction.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Turning Set Filter Topology

variable {P K : ℕ} {c : Center} {z : ℝ}

theorem Flat.limit (h : Flat P K c z) (hz : 0 < z) :
    (quotient c).val z 0 = reference P K z := by
  apply tendsto_nhds_unique (((quotient c).joint (quotient_origin c hz.le)).comp
    (constant_weight z))
  apply tendsto_const_nhds.congr'
  filter_upwards [h,(constant_weight z).eventually (supported c hz)] with n hn he
  exact (he.2.trans hn.2).symm

theorem Flat.first_zero (h : Flat P K c z) (hz : 0 < z) :
    (quotient c).step.val z 0 = 0 := by
  apply tendsto_nhds_unique ((first_joint c hz).comp (constant_weight z))
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  simp only [Function.comp_apply,hn.2,h.limit hz,sub_self,mul_zero]

theorem Flat.second_zero (h : Flat P K c z) (hz : 0 < z) :
    second (quotient c) z = 0 := by
  apply tendsto_nhds_unique ((second_joint c hz).comp (constant_weight z))
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  simp only [Function.comp_apply,hn.2,h.limit hz,h.first_zero hz,sub_self,mul_zero]

theorem Flat.forces (h : Flat P K c z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : c.fits P K) (hz : 0 ≤ z) :
    1 < z ∧ Target P K c ∧ firstCoeff P (firstOddAtLeast K) z = 0 ∧
      second (quotient c) z = 0 := by
  have ht : 1 < z := by
    by_contra! hn
    obtain ⟨n,⟨hi,he⟩,hl⟩ := (h.and (eventually_gt_atTop 0)).exists
    exact (unit_strict hp hk ⟨hz,hn⟩ (resize c n hl) hc hi).ne he.symm
  have hz' := zero_lt_one.trans ht
  have he := h.limit hz'
  have hal := (quotient_limit c hz).symm.trans he
  obtain ⟨hb,hs,hl,hr⟩ := active (c.atWeight z hz) hp hk hc.1 hc.2 ht.le hal
  refine ⟨ht,⟨hb,hs,hl,hr⟩,?_,h.second_zero hz'⟩
  have ha := h.first_zero hz'
  rw [active_rate hp hk ht.le c hc he.symm] at ha
  exact (mul_eq_zero.mp ha).resolve_left (sub_pos.mpr (reference_lt P K c.k z)).ne'

theorem Flat.excludes_certified (h : Flat P K c z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : c.fits P K) (hz : 0 ≤ z) :
    ¬(Second.positiveCases P K ∨ Second.negativeCases P K) := by
  obtain ⟨ht,htg,he,hs⟩ := h.forces hp hk hc hz
  have hz' := zero_lt_one.trans ht
  rintro (hv|hv)
  · exact (htg.certified hz' he hv).ne hs.symm
  have hn := Second.negative_sign (c.atWeight z hz) htg.base htg.start htg.length hv hz' he
  rw [htg.curvature hz' he] at hs
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr (odd_lt_factor c.k (by positivity))) hn).ne hs

end Patterns.Weighted.LongPattern
