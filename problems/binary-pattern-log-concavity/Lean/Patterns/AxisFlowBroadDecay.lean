import Patterns.AxisFlowBroadShare
import Patterns.AxisFlowRemotePower

/-!
# One exponential bound for both discarded terms

A decay rate of one part in eight quadrillion suffices
after raising to the slot count. It absorbs both the
length of the semicircle and the factor in the second
difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def broadDecay (R : ℝ) := Real.exp (-(R/8000000000000000))

def broadWaste (c : Center) := 12*(slotsAt c:ℝ)*broadDecay (slotsAt c)

theorem broad_decay (hr : (10:ℝ)^18 ≤ R) :
    48*R^2*broadDecay R ≤ 1/10^12 := by
  have hp : 0 < R := by linarith only [hr]
  have hh : R^2*broadDecay R ≤ Real.exp (-37) := by
    rw [broadDecay,← Real.exp_log (by positivity : 0 < R^2),← Real.exp_add,Real.exp_le_exp,
      Real.log_pow,Nat.cast_ofNat]
    linarith only [remote_log hr,hr]
  have hn := circle_exp 37 (by norm_num : (↑(37:ℕ):ℝ) ≤ 37)
  linarith only [hh,hn]

theorem broad_waste_pos (c : Center) : 0 ≤ broadWaste c := by
  unfold broadWaste broadDecay
  positivity

theorem CompactBand.waste (h : CompactBand c z x m) :
    pulseEnd c z x*broadWaste c ≤ 1/10^12 := by
  have hh : (10:ℝ)^18 ≤ slotsAt c := by linarith only [h.scan.data.size]
  apply (mul_le_mul_of_nonneg_right h.length (broad_waste_pos c)).trans
  unfold broadWaste
  linarith only [broad_decay hh]

theorem broad_exponent (hr : 13 ≤ r) (ha : 0 ≤ a) (hh : a ≤ 1-1/7000000000000000) :
    a^(r-1) ≤ broadDecay r := by
  have hl : (13:ℝ) ≤ r := by exact_mod_cast hr
  unfold broadDecay
  refine angle_power hr hh ha ?_
  linarith only [hl]

end Patterns.Weighted.AxisFlow
