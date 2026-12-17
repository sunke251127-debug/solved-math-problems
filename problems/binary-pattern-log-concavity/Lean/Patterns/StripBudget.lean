import Patterns.StripSlack

/-! Only one of the two errors has to be paid at a time.
The sign of the limiting determinant is the parity of j. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

namespace Window
variable (w : Window)

def E : ℝ := if w.e=0 then 1 else (w.p:ℝ)+1

def H := w.R (w.r-1) w.s*w.R (w.r+1) w.s

theorem H_pos : 0 < w.H := by
  have := w.ranges
  have := w.enough
  exact mul_pos (w.R_pos _ _ (by omega) (by unfold r; omega)) w.right

theorem E_pos : 0 < w.E := by unfold E; split <;> positivity

theorem E_top : w.E ≤ (w.p:ℝ)+1 := by
  unfold E
  split
  · exact le_add_of_nonneg_left (by positivity)
  exact le_rfl

theorem loss_cap : w.δ ≤ w.n := by
  have hs : (3:ℝ) ≤ w.p := by exact_mod_cast w.hp
  have hn : (1:ℝ) ≤ w.n := by exact_mod_cast (show 1 ≤ w.n by have := w.enough; omega)
  have hv : 0 ≤ 6*(w.p:ℝ)-14+w.m.z := by linarith only [hs,w.m.hz]
  unfold δ loss
  linarith only [hn,div_nonneg w.m.hz hv]

theorem transfer (h : ((w.n:ℝ)-w.δ)*w.H*w.C^2 ≤ (w.n:ℝ)*w.S*(w.B w.r)^2) :
    w.target := by
  have hd : (w.n:ℝ)*(w.s+1)*(w.B (w.r-1)*w.B (w.r+1)) <
      ((w.n:ℝ)-w.δ)*w.s*w.H := w.diagonal
  unfold target
  apply lt_of_mul_lt_mul_left _ w.n_pos.le
  linarith only [mul_lt_mul_of_pos_right hd (sq_pos_of_pos w.C_pos),
    mul_le_mul_of_nonneg_left h w.s_pos.le]

theorem positive_case (hh : w.H ≤ (w.B w.r)^2)
    (hm : w.C^2-w.S ≤ w.E) (hp : (w.n:ℝ)*w.E ≤ w.δ*w.C^2) : w.target := by
  apply w.transfer
  have hv : ((w.n:ℝ)-w.δ)*w.C^2 ≤ w.n*w.S := by
    linarith only [mul_le_mul_of_nonneg_left hm w.n_pos.le,hp]
  linarith only [mul_le_mul_of_nonneg_left hh
      (mul_nonneg (sub_nonneg.mpr w.loss_cap) (sq_nonneg w.C)),
    mul_le_mul_of_nonneg_right hv (sq_nonneg (w.B w.r))]

theorem negative_case {X : ℝ} (hh : w.H-(w.B w.r)^2 ≤ X)
    (hm : w.C^2 ≤ w.S) (hp : (w.n:ℝ)*X ≤ w.δ*(w.B w.r)^2) : w.target := by
  apply w.transfer
  have hv : ((w.n:ℝ)-w.δ)*w.H ≤ w.n*(w.B w.r)^2 := by
    rcases le_total w.H ((w.B w.r)^2) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h w.n_pos.le,mul_pos w.loss_pos w.H_pos]
    linarith only [mul_le_mul_of_nonneg_left h w.loss_pos.le,
      mul_le_mul_of_nonneg_left hh w.n_pos.le,hp]
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg w.C),
    mul_le_mul_of_nonneg_left hm (mul_nonneg w.n_pos.le (sq_nonneg (w.B w.r)))]

theorem exact_det :
    w.C^2-w.S=(-w.m.z)^w.j*(if w.e=0 then 1 else (w.p:ℝ)+1-w.m.z) := by
  have := w.ranges
  have h := cassini w.m (w.r-1)
  rw [show w.r-1+1=w.r by omega,show w.r-1+2=w.r+1 by omega,w.edge,w.width] at h
  rw [C,S,h]
  have := w.he
  rcases (show w.e=0 ∨ w.e=1 by omega) with e|e
  · rw [e,Nat.cast_zero,if_pos rfl,zero_mul,zero_sub,mul_one,
      show w.j=w.r-1+1 by unfold r; omega,pow_succ]
  rw [e,Nat.cast_one,if_neg (by decide),one_mul,show w.r-1=w.j by unfold r; omega]

theorem det_pos (i : ℕ) (hi : w.j=2*i) : w.C^2-w.S ≤ w.E := by
  rw [exact_det,hi,pow_mul,neg_sq]
  have hz : (w.m.z^2)^i ≤ 1 :=
    pow_le_one₀ (sq_nonneg _) (pow_le_one₀ w.m.hz w.m.hz')
  apply le_trans _ (show (w.m.z^2)^i*w.E ≤ w.E from mul_le_of_le_one_left w.E_pos.le hz)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold E
  split
  · exact le_rfl
  exact sub_le_self _ w.m.hz

theorem det_neg (i : ℕ) (hi : w.j=2*i+1) : w.C^2 ≤ w.S := by
  apply sub_nonpos.mp
  rw [exact_det,hi,pow_succ,pow_mul,neg_sq]
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr w.m.hz)
  split
  · norm_num
  linarith only [w.m.hz',Nat.cast_nonneg (α:=ℝ) w.p]

end Window

end Patterns.Weighted.Strip
