import Patterns.AxisBandGrowth
import Patterns.AxisBandOrder

/-!
# Ordering the ordinary derivatives of the two gaps

Strict ordering holds for a positive logarithmic drop at a
return and distinct weights when the first odd score exceeds one.
A linear reference and singleton components are included separately.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis LocalAxis Low Set

variable {P K J j : ℕ} {z u v : ℝ} {i m : Center}

theorem ordinary_eq (hp : 1 ≤ P) (hz : 0 < z) (j : ℕ) :
    drop P j z / z = scale 1 j * ((j:ℝ)+1) / (P:ℝ)^2 *
      marginal (j/2) (z/(P:ℝ)^2) := by
  unfold drop marginal
  field_simp
  <;> ring

theorem ordinary_strict (hp : 1 ≤ P) (hu : 0 < u) (huv : u < v) (hj : 2 ≤ j) :
    drop P j u / u < drop P j v / v := by
  rw [ordinary_eq hp hu,ordinary_eq hp (hu.trans huv)]
  apply mul_lt_mul_of_pos_left _ (by unfold scale; positivity)
  apply marginal_strict (show 1 ≤ j/2 by omega)
  · exact show 0 < u/(P:ℝ)^2 by positivity
  · exact show 0 < v/(P:ℝ)^2 by have := hu.trans huv; positivity
  exact div_lt_div_of_pos_right huv (by positivity)

theorem ordinary_mono (hp : 1 ≤ P) (hu : 0 < u) (huv : u ≤ v) (j : ℕ) :
    drop P j u / u ≤ drop P j v / v := by
  rcases huv.eq_or_lt with rfl|h
  · exact le_rfl
  rcases lt_or_ge j 2 with hj|hj
  · rw [ordinary_eq hp hu,ordinary_eq hp (hu.trans h),show j/2=0 by omega]
    have hv := hu.trans h
    have he (x : ℝ) (hx : 0 < x) : marginal 0 x = 1 := by
      simp [marginal,response,logSum,Slope.odd,Slope.rest,hx.ne']
    rw [he _ (by positivity),he _ (by positivity)]
  exact (ordinary_strict hp hu h hj).le

theorem fall_div (f : ℝ → ℝ) (hz : 0 < z) : fall f z / z = -deriv f z := by
  rw [fall,mul_div_cancel_right₀ _ hz.ne']

theorem Edge.ordinary (hi : Edge P K J .left u i) (hm : Edge P K J .right v m)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (huv : u ≤ v) :
    deriv m.gap v ≤ deriv i.gap u := by
  have hu := zero_lt_one.trans (hi.arithmetic hp hk).2
  have hv := hu.trans_le huv
  rw [← neg_le_neg_iff,← fall_div _ hu,← fall_div _ hv]
  rcases le_or_gt (fall i.gap u) 0 with h|h
  · exact (div_nonpos_of_nonpos_of_nonneg h hu.le).trans
      (div_nonneg (hm.right_bound hp hv) hv.le)
  have he : oddBranch P (firstOddAtLeast K) u < scale 1 K :=
    lt_of_not_ge fun hh => h.not_ge (hi.left_flat hu hh)
  have ha : oddBranch P (firstOddAtLeast K) v ≤ scale 1 K := by
    rcases huv.eq_or_lt with rfl|h'
    · exact he.le
    exact (oddGap_strict (firstOddAtLeast_pos K hk) (by positivity)
      (div_lt_div_of_pos_right h' (show 0 < (P:ℝ)^2 by positivity))).le.trans he.le
  exact (div_le_div_of_nonneg_right (hi.left_bound hp hu) hu.le).trans
    ((ordinary_mono hp hu huv _).trans
      (div_le_div_of_nonneg_right (hm.right_odd hp hv ha) hv.le))

theorem Edge.ordinary_strict (hi : Edge P K J .left u i) (hm : Edge P K J .right v m)
    (hp : 1 ≤ P) (hk : 2 ≤ K) (huv : u < v) (h : 0 < fall i.gap u) :
    deriv m.gap v < deriv i.gap u := by
  have hk' : 1 ≤ K := by omega
  have hu := zero_lt_one.trans (hi.arithmetic hp hk').2
  have hv := hu.trans huv
  have he : oddBranch P (firstOddAtLeast K) u < scale 1 K :=
    lt_of_not_ge fun hh => h.not_ge (hi.left_flat hu hh)
  have ha : oddBranch P (firstOddAtLeast K) v ≤ scale 1 K :=
    (oddGap_strict (firstOddAtLeast_pos K hk') (by positivity)
      (div_lt_div_of_pos_right huv (show 0 < (P:ℝ)^2 by positivity))).le.trans he.le
  rw [← neg_lt_neg_iff,← fall_div _ hu,← fall_div _ hv]
  exact ((div_le_div_of_nonneg_right (hi.left_bound hp hu) hu.le).trans_lt
    (AxisBand.ordinary_strict hp hu huv (hk.trans (le_firstOddAtLeast K)))).trans_le
      (div_le_div_of_nonneg_right (hm.right_odd hp hv ha) hv.le)

end Patterns.Weighted.AxisBand
