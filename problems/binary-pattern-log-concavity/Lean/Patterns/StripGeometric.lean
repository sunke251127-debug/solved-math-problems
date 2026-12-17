import Patterns.StripEndpoint
import Patterns.StripPairs

/-! The lonely monomer is paired about a half-integer if necessary.
The geometric mean controls precisely the two delays in the negative determinant. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

namespace Window
variable (w : Window)

def G (a : ℕ) := Real.sqrt (w.f a*w.f (a+w.p))

theorem G_nn (a : ℕ) : 0 ≤ w.G a := Real.sqrt_nonneg _

theorem G_sq (a : ℕ) : w.G a^2=w.f a*w.f (a+w.p) :=
  Real.sq_sqrt (mul_nonneg (w.f_nn _) (w.f_nn _))

theorem pair_bound {a i j : ℕ} (h : i+j=w.p) :
    w.f a*w.f (a+w.p) ≤ w.f (a+i)*w.f (a+j) := by
  have H := track_kernel w.m w.p w.s w.hp w.boundary 0 (by omega)
  have hh := H.translate (Nat.zero_le i) (show w.n+1-(a+j) ≤ w.n+1-a by omega)
  rw [Nat.sub_zero,Nat.sub_zero,Nat.sub_sub,Nat.sub_sub,show a+j+i=a+w.p by omega,
    track_at,track_at,track_at,track_at,mul_comm,mul_comm (row _ _ _ _ _ (a+j))] at hh
  exact hh

theorem paired {a i j : ℕ} (h : i+j=w.p) :
    2*w.G a ≤ w.f (a+i)+w.f (a+j) := by
  have he : 0 ≤ w.f (a+i)+w.f (a+j) := add_nonneg (w.f_nn _) (w.f_nn _)
  nlinarith only [he,w.G_sq a,w.pair_bound (a:=a) h,sq_nonneg (w.f (a+i)-w.f (a+j))]

theorem edge_floor (b : ℕ) : w.f b ≤ row w.m w.p w.s w.n w.e b := by
  have he := w.he
  rcases (show w.e=0 ∨ w.e=1 by omega) with h|h
  · rw [h]; exact le_rfl
  rw [h,start,w.edge,h,Nat.cast_one,one_mul]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => nn _ _ _ _ _ _)

theorem one_leg (a : ℕ) :
    ((w.p:ℝ)-1)*w.G a ≤ row w.m w.p w.s w.n (1+w.e) a := by
  have hp := w.hp
  rw [Nat.add_comm 1 w.e]
  apply le_trans _ (partial_row w.m w.p w.s w.n w.e a (w.p-1) (by omega))
  apply le_trans _ (sum_le_sum fun b _ => w.edge_floor (a+b+1))
  let F (i : ℕ) := w.f (a+i+1)
  have ht : (∑ _ ∈ range (w.p-1), 2*w.G a) ≤
      ∑ i ∈ range (w.p-1), (F i+F (w.p-1-1-i)) := by
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    simp only [F,Nat.add_assoc]
    exact w.paired (by omega)
  rw [sum_add_distrib,sum_range_reflect F] at ht
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ w.p),Nat.cast_one] at ht
  change _ ≤ ∑ i ∈ range (w.p-1), F i
  linarith only [ht]

theorem odd_floor (i : ℕ) (hi : w.j=2*i+1) :
    ((w.p:ℝ)-1)^w.j*w.G (w.p*i) ≤ w.B w.r := by
  have := w.hp
  have := w.hs
  have ht := backbone w.m w.p w.s w.n w.hp (by omega) (1+w.e) 0 i
  rw [zero_add,show 1+w.e+2*i=w.r by unfold r; omega] at ht
  rw [B_at,hi,pow_succ]
  apply le_trans _ ht
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left (w.one_leg _)
  exact pow_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ w.p by omega))) _

end Window

end Patterns.Weighted.Strip
