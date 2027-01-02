import Patterns.AxisFlowTrioGain

/-!
# Width-three centers at the third starting width

For scores at least four and activity at least one,
the score estimate is stronger than the line 2/3−4z/27.
The other cases follow from the unit and low-score theorems.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv RowNewton

variable {p k r s i j n a b t u d K P : ℕ} {e : Bool} {Z z x y w A B C M L D : ℝ}
  {m : Model Z} {c : Center}

namespace Trio

theorem under (hz : 0 ≤ z) : bound k z ≤ (k:ℝ)+1 := by
  unfold bound
  have hd := divisor_pos k
  apply (sub_le_self _ (show 0 ≤ z/divisor k by positivity)).trans
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)]

theorem words (hp : c.p=3) (hk : 4 ≤ c.k) (hz : 1 ≤ z)
    (hi : 0 < c.row z c.k) : bound c.k z ≤ c.gap z := by
  have hz' : 0 ≤ z := zero_le_one.trans hz
  rcases (c.row_nonneg (c.k+1) hz').eq_or_lt with he|hj
  · rw [Center.gap,← he,mul_zero,zero_div,sub_zero,mul_one]
    exact under hz'
  have hb : (c.atWeight z hz').model.boundary=((decide (c.base ≠ c.start)).toNat:ℝ) := by
    cases hx : c.base <;> cases hy : c.start <;>
      simp [Family.model,Center.atWeight,hx,hy]
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  rw [literal hp hz'] at hi
  have h := gain (show 1 ≤ (c.atWeight z hz').model.z from hz) hb hk
    (by omega) (by omega) (by omega) (show c.k+rowShift c-1+(c.k+degreeShift c) ≤ c.n-offset c by
      have hx := RowNewton.room hp hz' hj
      omega) hi
  rw [Center.gap,literal hp hz',literal hp hz',literal hp hz',
    show c.k-1+rowShift c=c.k+rowShift c-1 by omega,
    show c.k-1+degreeShift c=c.k+degreeShift c-1 by omega,
    show c.k+1+rowShift c=c.k+rowShift c+1 by omega,
    show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega]
  exact h

theorem line (hk : 4 ≤ k) (hz : 0 ≤ z) : (2:ℝ)/3-4*z/27 < bound k z := by
  have hl : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have hm : 7 ≤ divisor k := le_max_left _ _
  have ha : 2/3 < ((k:ℝ)+1)/((k:ℝ)+2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  apply lt_of_lt_of_le (sub_lt_sub_right ha (4*z/27))
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (divisor_pos k) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hm hz,hz]

theorem strict (hp : c.p=3) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 3 1 z < c.gap z := by
  have hc : c.fits 3 1 := ⟨hp.ge,c.hk⟩
  rcases le_or_gt z 1 with hu|hu
  · exact unit_strict (by decide) le_rfl ⟨hz,hu⟩ c hc hi
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) hc hk hz hi
  rw [reference_one (P:=3) (by decide) hz]
  norm_num [scale,Ray.rate]
  linarith only [(line hk hz).trans_le (words hp hk hu.le hi)]

end Trio

end Patterns.Weighted.AxisFlow
