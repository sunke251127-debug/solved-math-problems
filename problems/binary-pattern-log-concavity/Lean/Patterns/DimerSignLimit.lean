import Patterns.DimerSignFraction
import Patterns.DimerSignSimple

/-!
# The exact limiting rate and its strict increase

At and after the crossing, the numerator of the loss is
nonnegative and strictly increases. The positive denominator
is nonincreasing. Both limits follow by evaluation at zero.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Set Filter Topology

variable {p : Frame} {b : ℕ} {Z : ℝ}

theorem reverse_limit (n : ℕ) (f : ℤ → ℝ) :
    Tendsto (fun z : ℝ => reverseAt n f z⁻¹) atTop (𝓝 (f n)) := by
  have ht : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (show Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id)
  rw [← reverse_zero n f]
  exact ((reverse_continuous n f).tendsto 0).comp ht

theorem Frame.rate_limit (hr : p.r=2*b+1) :
    Tendsto (fun z : ℝ => -p.normalized z / z) atTop (𝓝 (p.topRate b)) := by
  have hn := (reverse_limit p.r p.coefficient).neg.const_mul ((p.k:ℝ)+1)
  have hd := (reverse_limit b p.mid).pow 2
  rw [← Frame.rate_coeff hr]
  apply (hn.div hd (sq_pos_of_pos (Frame.middle_pos hr)).ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  exact (Frame.fraction hr hz).symm

theorem Frame.increasing (hr : p.r=2*b+1) (hZ : 0 < Z) (he : p.reversed Z⁻¹=0) :
    StrictMonoOn (fun z => -p.normalized z / z) (Ici Z) := by
  intro x hx y _ hxy
  have hx' : Z ≤ x := hx
  have hu := hZ.trans_le hx'
  have hv := hu.trans hxy
  have hi : y⁻¹ < x⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt hu hxy
  have hj : x⁻¹ ≤ Z⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hZ hx'
  have ha : p.reversed x⁻¹ ≤ 0 := by
    rw [← he]
    exact reverse_le p.lower_nat (inv_pos.mpr hu).le hj
  have hb := Frame.reverse_strict hr (inv_pos.mpr hv).le hi
  have hd := p.central_le b (inv_pos.mpr hv).le hi.le
  have hm := Frame.central_pos hr (inv_pos.mpr hv).le
  have hk : 0 < (p.k:ℝ)+1 := by positivity
  change -p.normalized x / x < -p.normalized y / y
  rw [Frame.fraction hr hu,Frame.fraction hr hv]
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_left (mul_nonneg hk.le (neg_nonneg.mpr ha)) (sq_pos_of_pos hm)
      (pow_le_pow_left₀ hm.le hd 2))
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (neg_lt_neg hb) hk) (sq_pos_of_pos hm))

end Patterns.Weighted.DimerSign
