import Patterns.StripGrowth

/-! For the smallest two delays the larger boundary supplies
one more monomer. Use a half-width square at delay one. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

namespace Window
variable (w : Window)

theorem two_large (hj : w.j=2) (hp : 6 ≤ w.p) : w.target := by
  have h : (6:ℝ) ≤ w.p := by exact_mod_cast hp
  apply w.even_sufficient 1 (by omega)
  have he := w.he
  rw [r,hj]
  have hx : (180:ℝ) ≤ (w.p:ℝ)^3 := by
    exact (by norm_num : (180:ℝ) ≤ 6^3).trans (pow_le_pow_left₀ (by norm_num) h _)
  have ht : 180*(w.p:ℝ) ≤ ((w.p:ℝ)^2)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) w.p)]
  rcases (show w.e=0 ∨ w.e=1 by omega) with ee|ee
  · rw [E,if_pos ee,ee]; push_cast; linarith only [ht]
  rw [E,if_neg (by omega),ee]
  push_cast
  have hl : (w.p:ℝ)+1 ≤ (w.p:ℝ)^2 := by nlinarith
  linarith only [mul_le_mul ht hl (by positivity) (by positivity)]

theorem half_width (a : ℕ) (ha : 2*(a+1) ≤ w.p) : w.G 0 ≤ w.f (a+1) := by
  have h := w.pair_bound (a:=0) (i:=a+1) (j:=w.p-(a+1)) (by omega)
  simp only [zero_add] at h
  have ht := mul_le_mul_of_nonneg_left
    (w.f_mono (by omega : a+1 ≤ w.p-(a+1))) (w.f_nn (a+1))
  have hg := w.G_sq 0
  rw [zero_add] at hg
  nlinarith only [hg,h,ht,w.f_nn (a+1),w.G_nn 0]

theorem first_square (hj : w.j=1) (q : ℕ) (hq : 2*(q+1) ≤ w.p) :
    (q:ℝ)^2*w.G (w.p*0) ≤ w.B w.r := by
  have := w.ranges
  have := w.he
  rw [B_at,Nat.mul_zero]
  refine (mul_le_mul_of_nonneg_left (w.half_width q hq) (sq_nonneg _)).trans ?_
  rw [show w.r=2 by unfold r; have := w.hr; omega]
  simpa only [zero_add] using square w.m w.p w.s w.n (by omega) 0 0 q (by omega)

theorem quarter (hp : 5 ≤ w.p) : 1/4 ≤ w.δ := by
  have ht : (5:ℝ) ≤ w.p := by exact_mod_cast hp
  have hv : 0 < 6*(w.p:ℝ)-14+w.m.z := by linarith only [ht,w.m.hz]
  rw [δ,loss,le_sub_comm,div_le_iff₀ hv]
  linarith only [ht,w.m.hz']

private theorem wide (u : ℝ) (hu : 0 ≤ u) :
    192*(u+20)*(u+20+1) ≤ (u+20-3)^4 := by
  linarith only [hu,sq_nonneg u,pow_nonneg hu 3,pow_nonneg hu 4]

theorem half_ratio (hj : w.j=1) (hn : 3*w.p ≤ w.n) :
    w.G 0 ≤ 2*w.f w.p := by
  have hp := w.hp
  have hs : w.s=2 := by have := w.hs; have := w.high; omega
  have h : w.f 0 ≤ 4*w.f w.p := by
    simp only [f,row,shifted,hs,if_pos (by omega : w.p ≤ w.n),if_pos (Nat.zero_le _),
      Nat.sub_zero,Nat.cast_choose_two,Nat.cast_sub (by omega : w.p ≤ w.n)]
    have h1 : 3*(w.p:ℝ) ≤ w.n := by exact_mod_cast hn
    have h2 : (3:ℝ) ≤ w.p := by exact_mod_cast hp
    have h3 : (w.n:ℝ) ≤ 2*(w.n-w.p:ℝ) := by linarith
    have h4 : (w.n:ℝ)-1 ≤ 2*(w.n-w.p-1:ℝ) := by linarith
    linarith only [mul_le_mul h3 h4 (by linarith) (by linarith)]
  have hg := w.G_sq 0
  rw [zero_add] at hg
  nlinarith only [hg,w.f_nn w.p,mul_le_mul_of_nonneg_right h (w.f_nn w.p)]

theorem one_large (hj : w.j=1) (hp : 20 ≤ w.p) : w.target := by
  have := w.high
  have := w.hs
  have h1 : (20:ℝ) ≤ w.p := by exact_mod_cast hp
  have h4 := wide ((w.p:ℝ)-20) (sub_nonneg.mpr h1)
  rw [sub_add_cancel] at h4
  by_cases h : w.n ≤ 3*w.p
  · let q := w.p/2-1
    have hq : 2*(q+1) ≤ w.p := by unfold q; omega
    apply w.odd_sufficient 0 (by omega) (by positivity) (w.first_square hj q hq)
    have h2 : (w.p:ℝ) ≤ 2*(q:ℝ)+3 := by exact_mod_cast (show w.p ≤ 2*q+3 by unfold q; omega)
    have h3 : (w.n:ℝ) ≤ 3*(w.p:ℝ) := by exact_mod_cast h
    have h5 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ w.p-3)
      (by linarith : (w.p:ℝ)-3 ≤ 2*q) 4
    linarith only [h4,h5,mul_le_mul h3 w.E_top w.E_pos.le (by positivity),
      mul_le_mul_of_nonneg_right (w.quarter (by omega)) (sq_nonneg ((q:ℝ)^2))]
  have ht : w.r=2 := by have := w.hr; have := w.he; unfold r; omega
  apply w.odd_sufficient 0 (by omega) (show 0 ≤ ((w.p:ℝ)-1)^2/2 by positivity)
  · rw [B_at,ht,Nat.mul_zero]
    have hv := square w.m w.p w.s w.n (by omega) 0 0 (w.p-1) (by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one,zero_add,Nat.sub_add_cancel (by omega)] at hv
    change ((w.p:ℝ)-1)^2*w.f w.p ≤ w.R 2 w.s at hv
    linarith only [hv,mul_le_mul_of_nonneg_left (w.half_ratio hj (by omega))
      (sq_nonneg ((w.p:ℝ)-1))]
  have h3 : (w.n:ℝ) ≤ 12*(w.p:ℝ) := by
    have hh := w.short
    rw [show w.s=2 by omega] at hh
    exact_mod_cast (by omega : w.n ≤ 12*w.p)
  have h5 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ w.p-3)
    (by linarith : (w.p:ℝ)-3 ≤ w.p-1) 4
  linarith only [h4,h5,mul_le_mul h3 w.E_top w.E_pos.le (by positivity),
    mul_le_mul_of_nonneg_right (w.quarter (by omega)) (sq_nonneg (((w.p:ℝ)-1)^2/2))]

end Window

end Patterns.Weighted.Strip
