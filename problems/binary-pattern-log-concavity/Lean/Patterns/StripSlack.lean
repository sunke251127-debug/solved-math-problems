import Patterns.StripWindow

/-! Transfer the loss between successive tiles to a multiplicative
improvement of the product bound at fixed binomial degree. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

namespace Window
variable (w : Window)

theorem top (i t : ℕ) (h : w.c+i=t+1) :
    (unitPart ⊛ tiles w.m w.p w.c i) (w.n+1)=w.R i (t+1) := by
  rw [expansion,h,tiled_track,raise,track]
  rfl

theorem reserve_at (i t : ℕ) (h : w.c+i=t+1) :
    available (w.c+i) (tiles w.m w.p w.c i) (w.n+1) =
    ((t:ℝ)+1)*w.R i (t+1)/w.R i t := by
  rw [available,w.top i t h,tiles_at _ _ t _ _ h,h,Nat.cast_add,Nat.cast_one]
  rfl

theorem reserve_bounds :
    ((w.s:ℝ)+1)*w.R w.r (w.s+1)/w.B w.r+w.δ <
      (w.s:ℝ)*w.R (w.r-1) w.s/w.B (w.r-1) ∧
    (w.s:ℝ)*w.R (w.r-1) w.s/w.B (w.r-1) ≤ w.n := by
  have := w.ranges
  have hi : w.c+(w.r-1)=w.s-1+1 := by omega
  have hj : w.c+w.r=w.s+1 := by omega
  have hu : 0 < tiles w.m w.p w.c (w.r-1) (w.n+1) := by
    rw [tiles_at _ _ _ _ _ hi]
    have h := w.B_pos (w.r-1) (by omega) (by omega)
    rw [B_prev] at h
    exact h
  have hv : 0 < tiles w.m w.p w.c ((w.r-1)+1) (w.n+1) := by
    rw [show w.r-1+1=w.r by omega,tiles_at _ _ _ _ _ hj]
    exact w.center
  have hx := all_insertions w.m w.p w.hp w.boundary w.c (w.r-1) (w.n+1) (by omega) hu hv
  have hy := (tiles_free w.m w.p w.c (w.r-1)).upper hu
  rw [show w.r-1+1=w.r by omega,w.reserve_at _ _ hj] at hx
  have hs : ((↑(w.s-1):ℝ)+1)=(w.s:ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
  rw [w.reserve_at _ _ hi,hs,show w.s-1+1=w.s by omega] at hx hy
  rw [B_at,B_prev]
  refine ⟨hx,hy.trans ?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  have hg : (1:ℝ) ≤ ↑(w.c+(w.r-1)) := by exact_mod_cast (by omega : 1 ≤ w.c+(w.r-1))
  linarith

private theorem algebra {n δ s a b d l u v : ℝ} (hn : 0 < n) (hs : 0 < s) (hδ : 0 < δ)
    (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hx : (s+1)*u/b+δ < s*l/a) (hy : s*l/a ≤ n) (hz : b*d ≤ v*u) :
    n*(s+1)*(a*d) < (n-δ)*s*(l*v) := by
  have ht : n*((s+1)*u/b) < (n-δ)*(s*l/a) := by
    linarith only [mul_lt_mul_of_pos_left hx hn,mul_le_mul_of_nonneg_left hy hδ.le]
  field_simp at ht
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [mul_lt_mul_of_pos_right ht hv,
    mul_le_mul_of_nonneg_left hz (show 0 ≤ n*(s+1)*a by positivity)]

theorem diagonal :
    (w.n:ℝ)*(w.s+1)*(w.B (w.r-1)*w.B (w.r+1)) <
      ((w.n:ℝ)-w.δ)*w.s*(w.R (w.r-1) w.s*w.R (w.r+1) w.s) := by
  have := w.ranges
  have ht : w.B w.r*w.B (w.r+1) ≤ w.R (w.r+1) w.s*w.R w.r (w.s+1) := by
    rw [B_at,B_next]
    exact forward w.m w.p w.s w.n w.hp w.boundary w.r (by omega)
  exact algebra w.n_pos w.s_pos w.loss_pos (w.B_pos _ (by omega) (by omega))
    (w.B_pos _ (by omega) (by omega)) w.right w.reserve_bounds.1 w.reserve_bounds.2 ht

end Window

end Patterns.Weighted.Strip
