import Patterns.FifthRows

/-!
# Verifying the adjacent-length polynomial

Reverse the weights first so the calculation at u = 0 also determines
the largest power of z. All coefficients in FifthRows are checked
against the count formulas by polynomial identity.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Horner

private def A (x u : ℝ) : ℝ :=
    (16*u^2 + 12*u + 1)*x^5 +
    (320*u^2 + 300*u + 30)*x^4 +
    (2640*u^2 + 3000*u + 355)*x^3 +
    (11200*u^2 + 15000*u + 2070)*x^2 +
    (24344*u^2 + 37488*u + 5944)*x +
    21600*u^2 + 37440*u + 6720

private def B (x u : ℝ) : ℝ :=
    (32*u^2 + 32*u + 6)*x^6 +
    (384*u^2 + 576*u + 144)*x^5 +
    (2240*u^2 + 4400*u + 1410)*x^4 +
    (7680*u^2 + 18240*u + 7200)*x^3 +
    (15728*u^2 + 43088*u + 20184)*x^2 +
    (17856*u^2 + 54624*u + 29376)*x +
    8640*u^2 + 28800*u + 17280

private def C (x u : ℝ) : ℝ :=
    (64*u^3 + 80*u^2 + 24*u + 1)*x^7 +
    (560*u^2 + 336*u + 21)*x^6 +
    (1120*u^3 + 2240*u^2 + 1932*u + 175)*x^5 +
    (5600*u^2 + 5880*u + 735)*x^4 +
    (3136*u^3 + 8120*u^2 + 9996*u + 1624)*x^3 +
    (6440*u^2 + 8904*u + 1764)*x^2 +
    (720*u^3 + 2160*u^2 + 3168*u + 720)*x

private theorem reverse_A (x : ℝ) {z : ℝ} (hz : 0 < z) :
    left x z = z^2*A x (1/z) := by
  unfold A left
  field_simp
  ring

private theorem reverse_B (x : ℝ) {z : ℝ} (hz : 0 < z) :
    center x z = z^2*B x (1/z) := by
  unfold B center
  field_simp
  ring

private theorem reverse_C (x : ℝ) {z : ℝ} (hz : 0 < z) :
    right x z = z^3*C x (1/z) := by
  unfold C right
  field_simp
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 25000000 in
private theorem expansion (x u : ℝ) :
    A (x+1) u * C (x+1) u * B x u ^ 2 - A x u * C x u * B (x+1) u ^ 2 =
      4 * R x u := by
  simp only [A,B,C,R,rows,sum,eval,
    r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22]
  push_cast
  ring

theorem identity (x : ℝ) {z : ℝ} (hz : 0 < z) :
    left (x+1) z * right (x+1) z * center x z ^ 2 -
      left x z * right x z * center (x+1) z ^ 2 =
      z^9 * (4 * R x (1/z)) := by
  rw [reverse_A _ hz, reverse_A _ hz, reverse_B _ hz, reverse_B _ hz,
    reverse_C _ hz,reverse_C _ hz,← expansion]
  ring

def factor (x : ℝ) :=
  27*(x+1)*(x+2)*(x+3)^3*(x+4)^4*(x+5)^4*(x+6)^4*(x+7)^2*(x+8)

set_option maxHeartbeats 3000000 in
theorem at_zero (x : ℝ) : R x 0 = factor x * (48+7*x-x^2) := by
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [← expansion]
  unfold A B C factor
  ring

theorem short {x : ℝ} (hx : 0 ≤ x) (hi : x ≤ 11) : 0 < R x 0 := by
  rw [at_zero]
  have he : 0 < 48+7*x-x^2 := by nlinarith
  exact mul_pos (by unfold factor; positivity) he

theorem long {x : ℝ} (hx : 12 ≤ x) : R x 0 < 0 := by
  rw [at_zero]
  have he : 48+7*x-x^2 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg (by unfold factor; positivity) he

end Patterns.Weighted.Fifth.Steps
