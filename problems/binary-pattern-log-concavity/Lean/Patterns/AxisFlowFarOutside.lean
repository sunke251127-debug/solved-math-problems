import Patterns.AxisFlowFarDecay

/-!
# Decay on the outer arc at high weights

Scale the exponent by r x. This quantity has a
uniform lower bound even when x has no fixed
positive lower bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def farOutside (c : Center) (x : ℝ) :=
  12*(slotsAt c:ℝ)*farDecay ((slotsAt c:ℝ)*x/1000000)

def farInside (c : Center) (z x : ℝ) :=
  12*(slotsAt c:ℝ)*farDecay ((slotsAt c:ℝ)*Density.share c.p x z)

theorem far_cut (hx : 0 < x) (hh : x < 1) (hm : m ≤ 164)
    (ht : |t| ≤ π) (hl : 1/20 ≤ (m:ℝ)*t) :
    waveCut x t ≤ 1-x/100000000 := by
  have hg : x ≤ phaseVar x := by
    have hw : x ≤ Density.geom x := by
      rw [Density.geom,le_div_iff₀ (sub_pos.mpr hh)]
      linarith only [sq_nonneg x]
    rw [phaseVar]
    linarith only [hw,sq_nonneg (Density.geom x)]
  have hv : (m:ℝ) ≤ 164 := by exact_mod_cast hm
  have hd : 1/12000000 ≤ t^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) hl 2,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) hv 2) (sq_nonneg t)]
  have hw : x/12000000 ≤ phaseVar x*t^2 := by
    linarith only [mul_le_mul hg hd (by norm_num) (hx.le.trans hg)]
  linarith only [angle_geo hx hh ht (by positivity) (by linarith only [hh]) hw,hx]

theorem far_power (hr : 13 ≤ r) (hx : 0 ≤ x) (ha : 0 ≤ a) (hh : a ≤ 1-x/100) :
    a^(r-1) ≤ farDecay ((r:ℝ)*x) := by
  have hl : (13:ℝ) ≤ r := by exact_mod_cast hr
  unfold farDecay
  exact angle_power hr hh ha (by linarith only [hx,mul_le_mul_of_nonneg_right hl hx])

theorem far_cut_power (hr : 13 ≤ r) (hn : r ≤ n+1) (hx : 0 < x) (hh : x < 1)
    (hm : m ≤ 164) (ht : |t| ≤ π) (hl : 1/20 ≤ (m:ℝ)*t) :
    waveCut x t^n ≤ farDecay ((r:ℝ)*x/1000000) := by
  have hw := wave_decay hh (arc_norm hx.le t)
  have ha : waveCut x t ≤ 1-(x/1000000)/100 := by
    linarith only [far_cut hx hh hm ht hl]
  rw [mul_div_assoc]
  exact (pow_le_pow_of_le_one hw.1.le hw.2 (by omega : r-1 ≤ n)).trans
    (far_power hr (by positivity) hw.1.le ha)

end Patterns.Weighted.AxisFlow
