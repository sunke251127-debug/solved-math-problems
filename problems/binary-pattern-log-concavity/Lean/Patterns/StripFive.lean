import Patterns.StripEnough

/-! At p = 3 the three central monomers have integer mean.
One comparison with a fixed binomial ratio removes the entire fifth delay
from the finite verification. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

namespace Window
variable (w : Window)

theorem pair_legs (a : ℕ) :
    (3:ℝ)*w.f (a+2) ≤ row w.m w.p w.s w.n (1+w.e) a := by
  have := w.hp
  have := w.hs
  rw [Nat.add_comm 1 w.e]
  apply le_trans _ (partial_row w.m w.p w.s w.n w.e a 3 w.hp)
  apply le_trans _ (sum_le_sum fun b _ => w.edge_floor (a+b+1))
  have ht : 2*w.f (a+2) ≤ w.f (a+1)+w.f (a+3) :=
    reflect w.m w.p w.s w.n (by omega) 0 _ _ _ (by omega)
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
  linarith only [ht]

theorem at_five (hj : w.j=5) : 243*w.f 10 ≤ w.B w.r := by
  have := w.hs
  have h1 := square w.m w.p w.s w.n (by omega) (1+w.e) 4 3 w.hp
  have h2 := square w.m w.p w.s w.n (by omega) (1+w.e+2) 0 3 w.hp
  rw [show 1+w.e+2+2=w.r by unfold r; omega] at h2
  rw [B_at,R]
  push_cast at h1 h2
  linarith only [h1,h2,w.pair_legs 8]

theorem anchor {u v t : ℕ} (hu : u ≤ v) (ht : t ≤ w.n) :
    w.f u*shifted t w.s v ≤ w.f v*shifted t w.s u := by
  have hk := track_kernel w.m w.p w.s w.hp w.boundary 0 (by omega)
  have hh := hk.translate hu (by omega : t+1 ≤ w.n+1)
  rw [track_at,track_at,track_at,track_at,mul_comm,mul_comm (row _ _ _ t _ u)] at hh
  exact hh

theorem ratio_five (hj : w.j=5) (hn : 35 ≤ w.n) : 90*w.f 6 ≤ 243*w.f 10 := by
  have ht := w.anchor (by decide : 6 ≤ 10) hn
  have := w.low
  have := w.high
  rcases (show w.s=5 ∨ w.s=6 by omega) with h|h <;>
    rw [h] at ht <;> norm_num [shifted,Nat.choose] at ht <;>
    linarith only [ht,w.f_nn 10]

theorem five (hj : w.j=5) (hp : w.p=3) : w.target := by
  have he := w.E_top
  rw [hp] at he
  norm_num at he
  have := w.high
  have := w.low
  rcases le_or_gt w.n 34 with hn|hn
  · have ht := w.odd_floor 2 (by omega)
    rw [hp,hj] at ht
    norm_num at ht
    apply w.odd_sufficient 2 (by omega) (by norm_num : (0:ℝ) ≤ 32)
    · rw [hp]; exact ht
    have ha : (w.n:ℝ) ≤ 34 := by exact_mod_cast hn
    linarith only [mul_le_mul ha he w.E_pos.le (by norm_num),w.loss_floor]
  have ht : w.n ≤ 252 := by
    have hb := w.short
    rw [hp] at hb
    have hu : w.s ≤ 6 := by omega
    nlinarith
  have hg : w.G (w.p*2) ≤ w.f 6 := by
    rw [hp]
    have hh := w.G_sq 6
    have hy := mul_le_mul_of_nonneg_left (w.f_mono (Nat.le_add_right 6 w.p)) (w.f_nn 6)
    change w.G 6 ≤ w.f 6
    nlinarith only [w.f_nn 6,w.G_nn 6,hh,hy]
  apply w.odd_sufficient 2 (by omega) (by norm_num : (0:ℝ) ≤ 90)
  · linarith only [hg,w.ratio_five hj hn,w.at_five hj]
  have ha : (w.n:ℝ) ≤ 252 := by exact_mod_cast ht
  linarith only [mul_le_mul ha he w.E_pos.le (by norm_num),w.loss_floor]

end Window

end Patterns.Weighted.Strip
