import Patterns.FourGrowth
import Patterns.FourLoss

/-! For odd j ≥ 3 split at q = 4/5. At smaller ratios the two
initial tiles pay the whole comparison. Near q = 1 use the loss bound. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

/-- Upper bound on the normalized loss in the odd comparison. -/
def Pays (t C Z L : ℝ) := t*Z*(C^2-L^2) ≤ C^2*L^2

theorem pays_short {t C Z L : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ Z) (hl : t*Z ≤ L^2) :
    Pays t C Z L := by
  unfold Pays
  linarith only [mul_nonneg (mul_nonneg ht hz) (sq_nonneg L),
    mul_le_mul_of_nonneg_left hl (sq_nonneg C)]

theorem pays_long {t C Z L R : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (hl : R*Z ≤ L^2) (h : 2*t*(C-L) ≤ R*C) : Pays t C Z L := by
  unfold Pays
  linarith only [mul_nonneg (mul_nonneg ht hz) (sq_nonneg (C-L)),
    mul_le_mul_of_nonneg_left h (mul_nonneg hz hc),
    mul_le_mul_of_nonneg_left hl (sq_nonneg C)]

theorem small_ratio {q : ℝ} (hq : 0 ≤ q) (hu : 5*q ≤ 4) :
    6*(1+q) ≤ (3+10*q)^2*(1-q) := by
  have hv : q ≤ 1 := by linarith only [hu]
  linarith only [hq,mul_le_mul_of_nonneg_right hu (sq_nonneg q),
    mul_le_mul_of_nonneg_left hv hq]

theorem large_ratio {q j s : ℝ} (hu : 4 ≤ 5*q) (hj : 3 ≤ j) (hs : s ≤ j+1) :
    54*s*(j+2) ≤ j^2*(3+10*q)^2 := by
  have ht : (11:ℝ)^2 ≤ (3+10*q)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hu]) 2
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg j),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ j+2 by linarith only [hj]),
    hj,sq_nonneg (j-3)]

namespace Site
variable (a : Site) (w : Law)

theorem t_ratio (ho : Odd a.j) :
    2*(a.t w:ℝ)*(1-a.q) ≤ ((a.j:ℝ)+1)*(1+a.q) := by
  have hh : 2*(a.h w:ℝ) ≤ (a.j:ℝ)+1 := by
    have : 2*a.h w ≤ a.j+1 := by
      obtain ⟨i,hi⟩ := ho
      unfold h
      cases w.e <;> simp <;> omega
    exact_mod_cast this
  have hs : (a.s:ℝ) ≤ (a.j:ℝ)+1 := by exact_mod_cast a.hhi
  unfold t
  rw [Nat.cast_add]
  have hd := a.qD
  rw [D_eq] at hd
  linarith only [hd,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr a.q_one),
    mul_le_mul_of_nonneg_right hs a.q_nn]

theorem small_budget (ho : Odd a.j) (hj : 3 ≤ a.j) (hu : 5*a.q ≤ 4) :
    27*(a.t w:ℝ) ≤ (a.j:ℝ)^2*(3+10*a.q)^2 := by
  have hv : 0 < 1-a.q := by linarith only [hu]
  have hm : (3:ℝ) ≤ a.j := by exact_mod_cast hj
  have hh : 27*((a.j:ℝ)+1) ≤ 12*(a.j:ℝ)^2 := by nlinarith only [hm,sq_nonneg ((a.j:ℝ)-3)]
  apply le_of_mul_le_mul_right _ hv
  linarith only [a.t_ratio w ho,mul_le_mul_of_nonneg_right hh
    (add_nonneg zero_le_one a.q_nn),
    mul_le_mul_of_nonneg_left (small_ratio a.q_nn hu) (sq_nonneg (a.j:ℝ))]

theorem odd_pays (ho : Odd a.j) (hj : 3 ≤ a.j) (hr : 1 ≤ a.r w) :
    Pays (a.t w) (w.total (a.r w)) (w.charge a.j) (a.L w) := by
  have hn := w.charge_nn a.j
  have ha := pow_le_pow_left₀ (add_nonneg (w.lead_nn _)
    (mul_nonneg a.q_nn (w.next_nn _))) (a.lower w hr) 2
  have hb := w.two_term a.q a.q_nn a.q_one a.j ho hj
  rcases le_total (5*a.q) 4 with hu|hu
  · apply pays_short (by positivity) hn
    linarith only [ha,hb,mul_le_mul_of_nonneg_left (a.small_budget w ho hj hu) hn]
  · have hq := large_ratio hu (show (3:ℝ) ≤ a.j by exact_mod_cast hj)
      (show (a.s:ℝ) ≤ (a.j:ℝ)+1 by exact_mod_cast a.hhi)
    apply pays_long (R:=2*a.s*((a.j:ℝ)+2)) (by positivity) (w.total_nn _) hn
    · linarith only [ha,hb,mul_le_mul_of_nonneg_left hq hn]
    · linarith only [a.loss w,mul_le_mul_of_nonneg_right (a.t_le w)
        (sub_nonneg.mpr (a.upper w))]

end Site

end Patterns.Four
