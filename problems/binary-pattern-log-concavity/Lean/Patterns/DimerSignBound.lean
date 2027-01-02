import Patterns.DimerSignLiteral
import Patterns.DimerSignFinite

/-!
# Strict bounds for literal three-bit centers

The two runs can be split either way. There is no upper limit
on the length of the word or the size of the positive weight,
and no support assumption is needed for the loss inequality.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Axis

variable {c : Center} {z : ℝ} {b : ℕ}

theorem literal_gap (hp : c.p=1) (hz : 0 < z) (hm : 3 ≤ Excess.excess c) :
    c.gap z = (frame c hm).normalized z := by
  rw [Center.gap,middle_row hp hz.le hm,left_row hp hz.le hm,right_row hp hz.le hm]
  exact (frame c hm).normalized_eq hz

theorem support (hp : c.p=1) (hz : 0 < z) (hm : 3 ≤ Excess.excess c) :
    0 < c.row z c.k := by
  rw [middle_row hp hz.le hm]
  exact (frame c hm).all_pos hz

theorem even_gap (hp : c.p=1) (hz : 0 < z) (he : Excess.R c c.k=2*b) :
    0 < c.gap z := by
  rcases lt_or_ge (Excess.excess c) 3 with hm|hm
  · have h := Excess.small hp hz hm
    unfold Excess.loss at h
    rw [div_lt_iff₀ hz,zero_mul] at h
    linarith only [h]
  rw [literal_gap hp hz hm]
  exact Frame.even_gap (p:=frame c hm) (b:=b) he hz

theorem odd_rate (hp : c.p=1) (hz : 0 < z) (hm : 3 ≤ Excess.excess c)
    (hr : Excess.R c c.k=2*b+1) :
    Excess.loss c z < (frame c hm).topRate b := by
  rw [Excess.loss,literal_gap hp hz hm]
  exact Frame.finite_rate (p:=frame c hm) (b:=b) hr hz

theorem bound (hp : c.p=1) (hz : 0 < z) :
    Excess.loss c z < 4/((c.k:ℝ)+1)+8/((Excess.excess c:ℝ)+4) := by
  rcases lt_or_ge (Excess.excess c) 3 with hm|hm
  · exact (Excess.small hp hz hm).trans (by positivity)
  rw [Excess.loss,literal_gap hp hz hm]
  exact (frame c hm).loss_bound hz

end Patterns.Weighted.DimerSign
