import Patterns.FourRegions

/-! The first odd delay. The exceptional boundary has four coefficients,
so we can retain the exact first moment and a third term in the lower bound. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open EdgePath.Law

namespace Site
variable (a : Site) (w : Law)

theorem q_first : (a.e:ℝ)*(1-a.q)=a.s*a.q := by
  have h := a.qD
  rw [D_eq] at h
  linarith only [h]

theorem first_plain (hj : a.j=1) (hw : w.e=false) :
    Pays (a.t w) (w.total (a.r w)) (w.charge a.j) (a.L w) := by
  have hr : a.r w=1 := by simp [r,hj,hw]
  have ht : a.t w=a.e := by simp [t,h,hj,hw]
  have he : a.L w=1+a.q := by
    apply mul_right_cancel₀ a.F_pos.ne'
    rw [LF,hr,Law.entry,Law.value_one,hw,add_mul,qF]
    simp [F,f,hj]
  rw [ht,hr,he,hj,Law.total_one,Law.charge,hw]
  norm_num [Pays]
  have hs : (a.s:ℝ) ≤ 2 := by exact_mod_cast (show a.s ≤ 2 by have := a.hhi; omega)
  have hx : (a.s:ℝ)*a.q ≤ 2*a.q := mul_le_mul_of_nonneg_right hs a.q_nn
  have hy : (a.e:ℝ)*w.z*(1-a.q) ≤ 2*a.q := by
    linarith only [a.q_first,hx,mul_le_mul_of_nonneg_left w.hz'
      (mul_nonneg (Nat.cast_nonneg a.e) (sub_nonneg.mpr a.q_one))]
  linarith only [mul_le_mul_of_nonneg_right hy (add_nonneg (by norm_num : (0:ℝ) ≤ 3) a.q_nn),
    mul_le_mul_of_nonneg_left a.q_one a.q_nn,sq_nonneg a.q]

theorem first_full (hj : a.j=1) (hw : w.e=true) :
    a.L w*a.F = a.F+(2+w.z)*a.f (a.j+1)+2*a.f (a.j+2)+a.f (a.j+3) := by
  rw [LF,show a.r w=2 by simp [r,hj,hw],Law.entry,w.value_step 0,
    Law.value_one,Law.value_one,Law.value_zero]
  norm_num [Law.up,hw,F,hj,f]
  ring

theorem first_loss (hj : a.j=1) (hw : w.e=true) :
    2*a.D*(w.total (a.r w)-a.L w) ≤ 3*(a.s:ℝ)*w.total (a.r w) := by
  have hc : w.total (a.r w)=6+w.z := by
    rw [show a.r w=2 by simp [r,hj,hw],w.total_step 0,Law.total_one,Law.total_zero,hw]
    norm_num
  rw [hc]
  have h2 : a.F-a.f (a.j+2) ≤ 2*(a.F-a.f (a.j+1)) := test_convex _ _ _
  have h3 : a.F-a.f (a.j+3) ≤ 3*(a.F-a.f (a.j+1)) := by
    simpa only [Nat.cast_ofNat] using test_loss a.n a.s a.j 3
  have hm : (6+w.z)*a.F-a.L w*a.F ≤ (9+w.z)*(a.F-a.f (a.j+1)) := by
    linarith only [h2,h3,a.first_full w hj hw]
  apply le_of_mul_le_mul_right _ a.F_pos
  have hz := mul_nonneg w.hz (mul_nonneg (Nat.cast_nonneg a.s) a.F_pos.le)
  linarith only [hz,mul_le_mul_of_nonneg_left hm a.D_pos.le,
    congrArg (fun x => (9+w.z)*x) a.delta]

theorem third_ratio :
    a.f (a.j+2)*(a.D-1)=a.f (a.j+1)*((a.e:ℝ)-1) := by
  have hh := a.hlen
  have he := a.two
  have hm := test_ratio a.n a.s (a.j+1) (by omega) a.hs
  rw [show a.n-(a.j+1)=a.n-a.j-1 by omega,show a.n-a.j-1-a.s=a.e-1 by unfold e; omega,
    Nat.cast_sub (by omega : 1 ≤ a.n-a.j),Nat.cast_sub (by omega : 1 ≤ a.e),Nat.cast_one] at hm
  exact hm

theorem first_terms (hj : a.j=1) (hw : w.e=true) (c d : ℝ)
    (hd : 0 ≤ d)
    (h1 : c*a.D ≤ (a.e:ℝ)) (h2 : d*(a.D-1) ≤ (a.e:ℝ)-1) :
    1+(2+w.z)*c+2*d*c ≤ a.L w := by
  have hq := a.qD
  have he := a.two
  have hr : 0 < a.D-1 := by
    rw [a.D_eq]
    have : (2:ℝ) ≤ a.e := by exact_mod_cast he
    linarith only [this,Nat.cast_nonneg (α:=ℝ) a.s]
  have hf : c*a.F ≤ a.f (a.j+1) := by
    rw [← a.qF]
    exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right (h1.trans_eq hq.symm) a.D_pos) a.F_pos.le
  have hg : d*a.f (a.j+1) ≤ a.f (a.j+2) := by
    apply le_of_mul_le_mul_right _ hr
    rw [third_ratio,mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (test_nn _ _ _)
      |>.trans_eq (mul_comm _ _)
  apply le_of_mul_le_mul_right _ a.F_pos
  have ht : 0 ≤ a.f (a.j+3) := test_nn _ _ _
  linarith only [a.first_full w hj hw,ht,hg,mul_le_mul_of_nonneg_left hf hd,
    mul_le_mul_of_nonneg_left hf (add_nonneg (by norm_num : (0:ℝ) ≤ 2) w.hz)]

end Site

end Patterns.Four
