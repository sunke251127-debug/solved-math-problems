import Patterns.AxisFlowFarBranch

/-!
# A signed comparison of the neighboring counts

For a negative level the mean of the ratios is
above one. Only the first interval of length 1/r
above one can contribute a nontrivial error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_above (hr : 1 ≤ R) (hk : S ≤ R+1) (hb : -2 ≤ b) (ha : 1 ≤ a)
    (hh : S*(1-a^2) ≤ b) :
    2*R*(1-a) ≤ b+4/R := by
  have hp := zero_lt_one.trans_le hr
  have he := sub_nonneg.mpr ha
  by_cases hw : 1 ≤ R*(a-1)
  · linarith only [hw,hb,show 0 ≤ 4/R by positivity]
  have hu : a-1 ≤ 1/R := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (not_le.mp hw).le
  have hl : a-1 ≤ 1 := by
    linarith only [hw,mul_le_mul_of_nonneg_right hr he]
  have hs := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (show 1 ≤ a^2 from one_le_pow₀ ha))
  rw [show 4/R=4*(1/R) by ring]
  linarith only [hh,hu,hs,mul_le_mul_of_nonneg_right hl he,
    mul_le_mul_of_nonneg_right (not_le.mp hw).le he]

theorem far_average (hr : 1 ≤ R) (hk : R ≤ S) (hk' : S ≤ R+1)
    (hb : -2 ≤ b) (ht : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : S*(1-u*v) ≤ b) :
    2*R*(1-(u+v)/2) ≤ b+4/R := by
  have hp := zero_lt_one.trans_le hr
  by_cases hd : 0 ≤ b
  · exact (average_score hp hk hd ht hu hv hc).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) hp.le))
  have hh : S*(1-((u+v)/2)^2) ≤ b :=
    (mul_le_mul_of_nonneg_left (show 1-((u+v)/2)^2 ≤ 1-u*v by
      linarith only [sq_nonneg (u-v)]) (hp.le.trans hk)).trans hc
  apply far_above hr hk' hb _ hh
  by_contra! ha
  exact hd ((mul_nonneg (hp.le.trans hk)
    (sub_nonneg.mpr (pow_le_one₀ (by positivity) ha.le))).trans hh)

end Patterns.Weighted.AxisFlow
