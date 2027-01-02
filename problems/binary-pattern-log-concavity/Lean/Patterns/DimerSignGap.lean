import Patterns.DimerSignLimit
import Patterns.DimerSignBound

/-!
# The exact sign in terms of the original neighboring counts

For positive weights the literal determinant agrees locally
with a polynomial. Local agreement suffices to transfer the
strictly negative derivative at the positive zero.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Axis Filter Topology

variable {c : Center} {z Z : ℝ} {b : ℕ}

def wordDet (c : Center) (z : ℝ) :=
  c.row z c.k ^ 2 - c.row z (c.k-1)*c.row z (c.k+1)

theorem word_det_eq (hp : c.p=1) (hz : 0 < z) (hm : 3 ≤ Excess.excess c) :
    wordDet c z = (frame c hm).determinant z := by
  rw [wordDet,middle_row hp hz.le hm,left_row hp hz.le hm,right_row hp hz.le hm]
  rfl

theorem delta_gap (hp : c.p=1) (hz : 0 < z) (hm : 3 ≤ Excess.excess c) :
    c.gap z = ((c.k:ℝ)+1)*wordDet c z / (c.row z c.k)^2 := by
  rw [literal_gap hp hz hm,word_det_eq hp hz hm,middle_row hp hz.le hm]
  rfl

theorem short_gap (hp : c.p=1) (hz : 0 < z) (hm : Excess.excess c < 3) :
    0 < c.gap z := by
  have h := Excess.small hp hz hm
  rw [Excess.loss,div_lt_iff₀ hz,zero_mul] at h
  linarith only [h]

theorem delta_short (hp : c.p=1) (hz : 0 < z) (hm : Excess.excess c < 3)
    (hc : 0 < c.row z c.k) : 0 < wordDet c z := by
  have h : 2*c.n < 2*Excess.S c (c.k+1) + Excess.R c (c.k+1) + Joint.offset c := by
    unfold Excess.excess Excess.S Excess.R at hm
    unfold Excess.S Excess.R
    omega
  rw [wordDet,Excess.empty hp hz.le (by omega : 1 ≤ c.k+1) h,mul_zero,sub_zero]
  exact sq_pos_of_pos hc

theorem delta_even (hp : c.p=1) (hz : 0 < z) (he : Excess.R c c.k=2*b)
    (hc : 0 < c.row z c.k) : 0 < wordDet c z := by
  rcases lt_or_ge (Excess.excess c) 3 with hm|hm
  · exact delta_short hp hz hm hc
  rw [word_det_eq hp hz hm]
  exact Frame.even_det (p:=frame c hm) (b:=b) he hz

theorem exact_limit (hp : c.p=1) (hm : 3 ≤ Excess.excess c)
    (hr : Excess.R c c.k=2*b+1) :
    Tendsto (Excess.loss c) atTop (𝓝 ((frame c hm).topRate b)) := by
  apply (Frame.rate_limit (p:=frame c hm) (b:=b) hr).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [Excess.loss,literal_gap hp hz hm]

end Patterns.Weighted.DimerSign
