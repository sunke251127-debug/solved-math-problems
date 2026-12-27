import Patterns.PermanentLine
import Patterns.RatioFixed
import Patterns.SlopeReference

/-!
# One slot in the central row

The only possible cutoff is one. Both the reference and the
literal gap are affine. Strictness at zero and at all large
weights therefore gives strictness everywhere, already at p = 2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter Set

variable {P K : ℕ} {c : Center} {z : ℝ}

theorem reference_one (hp : 1 ≤ P) (hz : 0 ≤ z) :
    reference P 1 z = scale 1 1 - Ray.rate P 1*z := by
  have hw : Slope.width P (firstOddAtLeast 1) = 0 := by
    change Slope.width P 1 = 0
    norm_num [Slope.width]
  have hh := Slope.upper hp 1 hz
  dsimp only at hh
  rw [hw,sub_zero] at hh
  exact le_antisymm hh (Slope.lower hp le_rfl hz)

theorem single_affine (hl : 2 ≤ c.p) (hr : c.k+rowShift c = 1) (hz : 0 ≤ z) :
    c.gap z = c.gap 0 - Space.speed c 0 0 1*z := by
  have hk := c.hk
  have hs : Space.atMost c (c.k-1) 0 := by
    apply Space.degree_le c hl
    intros
    omega
  have hm : Space.atMost c c.k 0 := by
    apply Space.degree_le c hl
    intros
    omega
  have hu : Space.atMost c (c.k+1) 1 := by
    apply Space.degree_le c hl
    intros
    omega
  unfold Center.gap Space.speed
  rw [Permanent.fixed hs hz,Permanent.fixed hm hz,Permanent.linear hu hz,
    Permanent.fixed hs le_rfl,Permanent.fixed hm le_rfl,Permanent.linear hu le_rfl]
  ring

theorem single (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (hl : 2 ≤ c.p) (hr : c.k+rowShift c = 1) :
    reference P K z < c.gap z := by
  have hh := hc.2
  have hk' := c.hk
  have hK : K = 1 := by omega
  subst K
  have hzero : reference P 1 0 < c.gap 0 :=
    unit_strict hp le_rfl (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) c hc
      ((c.support_fixed le_rfl hl c.k).mpr ((c.support_fixed hz hl _).mp hi))
  by_contra! h
  have hn := (c.support_fixed hz hl _).mp (FiniteAxis.upper_row hz h)
  have hN : Ratio.needed c ≤ c.n := by
    have hd : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
    have ho : offset c ≤ 1 := by unfold offset; split <;> omega
    rw [Ratio.needed,hr,show (1:ℕ)/2=0 by decide,zero_mul]
    split <;> omega
  have he := Ratio.strict_at_top hp (show firstOddAtLeast 1 ≤ P from hp) hc hN
  obtain ⟨w,hw,hw'⟩ := (he.and (eventually_ge_atTop z)).exists
  rw [single_affine hl hr hz,reference_one hp hz] at h
  rw [single_affine hl hr (hz.trans hw'),reference_one hp (hz.trans hw')] at hw
  rw [reference_one hp le_rfl,mul_zero,sub_zero] at hzero
  have hm : Ray.rate P 1 ≤ Space.speed c 0 0 1 := by
    by_contra! hm
    linarith only [hzero,h,mul_le_mul_of_nonneg_right hm.le hz]
  linarith only [h,hw,mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr hm)]

end Patterns.Weighted.AxisFlow
