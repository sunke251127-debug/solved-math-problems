import Patterns.FiniteAxisSign

/-!
# The quintic of the first possible failure

The degree-five comparison has just one positive root. Its rational
bracket is checked in Lean. The interpretation for words of length
eight is proved separately.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open IntPoly Set

def quintic (z : ℝ) :=
  24*z^5 - 276*z^4 - 502*z^3 - 259*z^2 - 52*z - 4

variable {x y t z : ℝ}

theorem quintic_value (z : ℝ) : quintic z = value z [-4,-52,-259,-502,-276,24] := by
  norm_num [quintic,value]
  ring

theorem quintic_rises (hx : 0 < x) (hy : x < y) (h : 0 ≤ quintic x) :
    quintic x < quintic y := by
  let f : Coeff := [-52,-259,-502,-276,24]
  have he (w : ℝ) : quintic w = -4 + w * value w f := by
    rw [quintic_value,value]
    norm_num [f]
  rw [he] at h
  have hi : 0 < value x f := by
    by_contra! hi
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos hx.le hi]
  rw [he,he]
  apply add_lt_add_right
  exact (mul_lt_mul_of_pos_right hy hi).trans_le (mul_le_mul_of_nonneg_left
    (increasing (by decide : rising f) hx hy.le hi) (hx.le.trans hy.le))

theorem quintic_root : ∃! t : ℝ, 0 < t ∧ quintic t = 0 := by
  have hc : Continuous quintic := by unfold quintic; fun_prop
  obtain ⟨t,⟨hl,_⟩,he⟩ := intermediate_value_Icc (by norm_num : (13:ℝ) ≤ 14)
    hc.continuousOn (show (0:ℝ) ∈ Icc (quintic 13) (quintic 14) by
      constructor <;> norm_num [quintic])
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hl
  refine ⟨t,⟨ht,he⟩,?_⟩
  rintro s ⟨hs,h⟩
  rcases lt_trichotomy s t with hst|hst|hst
  · exact False.elim ((quintic_rises hs hst h.ge).ne (h.trans he.symm))
  · exact hst
  exact False.elim ((quintic_rises ht hst he.ge).ne (he.trans h.symm))

theorem quintic_pos_iff (ht : 0 < t) (he : quintic t = 0) (hz : 0 ≤ z) :
    0 < quintic z ↔ t < z := by
  constructor
  · intro h
    have hz' : 0 < z := hz.lt_of_ne (by rintro rfl; norm_num [quintic] at h)
    rcases lt_trichotomy z t with hl|hl|hl
    · exact False.elim ((h.trans (quintic_rises hz' hl h.le)).ne he.symm)
    · exact False.elim (h.ne (hl ▸ he.symm))
    exact hl
  exact fun h => he.ge.trans_lt (quintic_rises ht h he.ge)

theorem quintic_enclosure (ht : 0 < t) (he : quintic t = 0) :
    13153526317580972003/10^18 < t ∧ t < 13153526317580972004/10^18 := by
  have hl : quintic (13153526317580972003/10^18) < 0 := by norm_num [quintic]
  have hr : 0 < quintic (13153526317580972004/10^18) := by norm_num [quintic]
  refine ⟨?_, (quintic_pos_iff ht he (by norm_num)).mp hr⟩
  have h := mt (quintic_pos_iff ht he (z:=13153526317580972003/10^18) (by norm_num)).mpr hl.not_gt
  exact (not_lt.mp h).lt_of_ne fun h' => hl.ne (h' ▸ he)

end Patterns.Weighted.FiniteAxis
