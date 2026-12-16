import Patterns.FourWindow
import Patterns.FourFirstPay

/-! The horizontal comparison. The even sign already gives the
normalized inequality. At the odd sign spend the spare Newton factor. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open EdgePath.Law

namespace Site
variable (a : Site) (w : Law)

private theorem odd_algebra (t C Z L F B H A : ℝ) (ht : 0 ≤ t) (hc : 0 < C)
    (hz : 0 ≤ Z) (hb : 0 < B) (he : L*F=B) (hl : Pays t C Z L)
    (hd : -Z*F^2 ≤ B^2-H) (ha : C^2-A = -Z) :
    t*C^2*H < (t+1)*A*B^2 := by
  have h₁ := mul_le_mul_of_nonneg_left hd (mul_nonneg ht (sq_nonneg C))
  rw [show A=C^2+Z by linarith only [ha]]
  rcases hz.eq_or_lt with h|h
  · rw [← h] at h₁ ⊢
    linarith only [h₁,mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hb)]
  unfold Pays at hl
  have h₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg F)
  rw [← he] at h₁ ⊢
  linarith only [h₁,h₂,mul_pos h (sq_pos_of_pos (he.trans_gt hb))]

private theorem even_algebra (t C Z B H A : ℝ) (ht : 0 ≤ t)
    (hb : 0 < B) (ha : 0 < A)
    (hd : Z*B^2 ≤ C^2*(B^2-H)) (he : C^2-A=Z) :
    t*C^2*H < (t+1)*A*B^2 := by
  rw [← he] at hd
  linarith only [mul_le_mul_of_nonneg_left hd ht,mul_pos ha (sq_pos_of_pos hb)]

theorem defect_eq (hr : 1 ≤ a.r w) :
    w.defect (a.r w-1) a.f=w.entry a.n (a.r w) a.s^2-
      w.entry a.n (a.r w-1) a.s*w.entry a.n (a.r w+1) a.s := by
  rw [Law.defect,Nat.sub_add_cancel hr,show a.r w-1+2=a.r w+1 by omega]
  rfl

theorem compare (hr : 1 ≤ a.r w) (hu : 0 < w.entry a.n (a.r w) a.s) :
    (a.t w:ℝ)*w.total (a.r w)^2*(w.entry a.n (a.r w-1) a.s*w.entry a.n (a.r w+1) a.s) <
      ((a.t w:ℝ)+1)*(w.total (a.r w-1)*w.total (a.r w+1))*w.entry a.n (a.r w) a.s^2 := by
  rcases Nat.even_or_odd a.j with ho|ho
  · apply even_algebra _ _ (w.charge a.j) _ _ _ (by positivity) hu
      (mul_pos (w.total_pos _) (w.total_pos _)) _ (w.total_even _ ho hr)
    rw [← a.defect_eq w hr]
    exact w.even_gain (test_ordered _ _) (test_nn _ _) (test_anti _ _) _ ho hr
  · apply odd_algebra _ _ _ _ _ _ _ _ (by positivity) (w.total_pos _)
      (w.charge_nn a.j) hu (a.LF w) (a.pays w ho hr) _ (w.total_odd _ ho hr)
    rw [← a.defect_eq w hr]
    exact w.odd_bound (test_ordered _ _) (test_nn _ _) (test_anti _ _) _ ho

theorem strict (hr : 1 ≤ a.r w) (hu : 0 < w.entry a.n (a.r w) a.s) :
    w.total (a.r w)^2*((a.s:ℝ)+1)*
      (w.entry a.n (a.r w-1) (a.s-1)*w.entry a.n (a.r w+1) (a.s+1)) <
    (a.s:ℝ)*w.total (a.r w-1)*w.total (a.r w+1)*w.entry a.n (a.r w) a.s^2 := by
  have h₁ := w.rectangle _ _ _ _ hr (a.length_bound w) (a.cap w) a.hs (a.t_pos w) hu
  have h₂ := a.compare w hr hu
  have hs : (0:ℝ) < a.s := by exact_mod_cast a.hs
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (a.t w:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (w.total (a.r w))),
    mul_lt_mul_of_pos_left h₂ hs]

end Site

end Patterns.Four
