import Patterns.AxisFlowThinChoice

/-!
# The odd loss in the mean of the two neighboring rows

The first retained odd index j has j+1 at
least as large as the number of slots. The
comparison remains useful for negative gaps.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_scale (hr : R ≤ (j:ℝ)+1) : R-1 ≤ R*scale 1 j ∧ scale 1 j ≤ 1 := by
  unfold scale
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hr]
  rw [div_le_iff₀ (by positivity)]
  linarith only []

theorem thin_mean (hr : 4 ≤ R) (hk : R ≤ L) (hj : L ≤ (j:ℝ)+1) (ht : 0 ≤ t)
    (hg : L*(1-u*v) ≤ oddGap j t) :
    (R-1)*(1+loss j t) ≤ R*((u+v)/2)^2 := by
  have hp : 0 < R := by linarith only [hr]
  have hl : 0 < L := hp.trans_le hk
  have hs : 0 ≤ loss j t := by unfold loss; positivity
  obtain ⟨ha,hb⟩ := thin_scale (hk.trans hj)
  have hd := mul_le_mul ha hj hl.le (show 0 ≤ R*scale 1 j by unfold scale; positivity)
  have hh : u*v ≤ ((u+v)/2)^2 := by linarith only [sq_nonneg (u-v)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hp.le)
  apply le_of_mul_le_mul_left _ hl
  rw [oddGap] at hg
  linarith only [mul_le_mul_of_nonneg_left hg hp.le,mul_le_mul_of_nonneg_right hd hs,
    mul_le_mul_of_nonneg_left hb hp.le,hk]

theorem thin_linear (hr : 4 ≤ R) (hm : 0 ≤ M) (_hw : 0 ≤ w) (hu : w < 1)
    (hl : 4*w ≤ (1-w)^2*t) (hh : (R-1)*(1+t) ≤ R*M^2) :
    (R-55/100)*(1+w) ≤ R*M*(1-w) := by
  have ha : 0 < R := by linarith only [hr]
  have hb : (R-55/100)^2 ≤ R*(R-1) := by linarith only [hr]
  have hd : (1+w)^2 ≤ (1+t)*(1-w)^2 := by linarith only [hl]
  have hf := mul_le_mul hb hd (sq_nonneg _) (le_trans (sq_nonneg _) hb)
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (sub_pos.mpr hu).le)
  linarith only [hf,mul_le_mul_of_nonneg_right hh
    (show 0 ≤ R*(1-w)^2 by positivity)]

end Patterns.Weighted.AxisFlow
