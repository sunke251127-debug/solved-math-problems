import Patterns.StripBudget

/-! Use the boundary subtraction before discarding positive
contributions. At the negative sign retain the product at both delays. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

namespace Window
variable (w : Window)

def f (a : ℕ) := row w.m w.p w.s w.n 0 a

theorem f_nn (a : ℕ) : 0 ≤ w.f a := by
  simp [f,row,shifted]
  split <;> positivity

theorem f_mono : Antitone w.f := by
  intro a b h
  unfold f
  rw [row,row,shifted,shifted]
  split
  next h =>
    rw [if_pos (by omega)]
    exact_mod_cast Nat.choose_le_choose _ (by omega : w.n-b ≤ w.n-a)
  split <;> positivity

theorem start_low (he : w.e=1) (a : ℕ) :
    0 ≤ endpoint w.m w.p w.s w.n a := by
  have ht : 0 ≤ spread w.m w.p w.s w.n 0 a := sum_nonneg (fun i _ => w.f_nn _)
  rw [endpoint,start,w.edge,he,Nat.cast_one,one_mul,one_mul]
  change 0 ≤ _ + w.f a - w.m.z*w.f (a+w.p)
  linarith only [ht,(mul_le_of_le_one_left (w.f_nn _) w.m.hz').trans
    (w.f_mono (Nat.le_add_right a w.p))]

theorem start_high (he : w.e=1) (a : ℕ) :
    endpoint w.m w.p w.s w.n a ≤ w.E*w.f a := by
  have ht : spread w.m w.p w.s w.n 0 a ≤ (w.p:ℝ)*w.f a := by
    apply le_trans (b:=∑ _ ∈ range w.p, w.f a)
    · exact sum_le_sum fun _ _ => w.f_mono (by omega)
    simp
  rw [endpoint,start,w.edge,he,Nat.cast_one,one_mul,one_mul,E,if_neg (by omega)]
  change _+w.f a-w.m.z*w.f (a+w.p) ≤ _
  linarith only [ht,mul_nonneg w.m.hz (w.f_nn (a+w.p))]

theorem defect_eq :
    defect w.m w.p w.s w.n (w.r-1) 0 = (w.B w.r)^2-w.H := by
  have := w.ranges
  rw [defect,show w.r-1+1=w.r by omega,show w.r-1+2=w.r+1 by omega,H,B_at]
  rfl

theorem det_low (i : ℕ) (hi : w.j=2*i) : w.H ≤ (w.B w.r)^2 := by
  apply sub_nonneg.mp
  rw [← defect_eq]
  have := w.ranges
  have := w.he
  have := w.low
  rcases (show w.e=0 ∨ w.e=1 by omega) with he|he
  · obtain _|i := i
    · omega
    rw [show w.r-1=2*i+1 by unfold r; omega]
    refine le_trans ?_ (defect_odd w.m w.p w.s w.n w.hp w.boundary _ _ (by omega))
    rw [endpoint,w.edge,he,Nat.cast_zero,zero_mul,zero_sub,neg_mul,neg_mul_neg]
    exact mul_nonneg (mul_nonneg (pow_nonneg w.m.hz _) (w.f_nn _))
      (mul_nonneg w.m.hz (w.f_nn _))
  rw [show w.r-1=2*i by unfold r; omega]
  refine le_trans ?_ (defect_even w.m w.p w.s w.n w.hp w.boundary _ _ (by omega))
  exact mul_nonneg (mul_nonneg (pow_nonneg w.m.hz _) (w.f_nn _)) (w.start_low he _)

theorem det_high (i : ℕ) (hi : w.j=2*i+1) :
    w.H-(w.B w.r)^2 ≤ w.E*(w.f (w.p*i)*w.f (w.p*i+w.p)) := by
  have hz (k : ℕ) := pow_le_one₀ (n:=k) w.m.hz w.m.hz'
  have hx : -defect w.m w.p w.s w.n (w.r-1) 0=w.H-(w.B w.r)^2 := by
    rw [w.defect_eq,neg_sub]
  rw [← hx]
  have := w.ranges
  have := w.he
  have := w.low
  rcases (show w.e=0 ∨ w.e=1 by omega) with he|he
  · rw [show w.r-1=2*i by unfold r; omega,E,if_pos he,one_mul]
    apply le_trans (neg_le_neg (defect_even w.m w.p w.s w.n w.hp w.boundary _ _ (by omega)))
    rw [endpoint,w.edge,he,Nat.cast_zero,zero_mul,zero_sub,mul_neg,neg_neg,zero_add]
    change w.m.z^_ * w.f _ * (w.m.z*w.f _) ≤ _
    linarith only [mul_le_of_le_one_left
      (mul_nonneg (w.f_nn (w.p*i)) (w.f_nn (w.p*i+w.p)))
      (show w.m.z^(2*i)*w.m.z ≤ 1 by rw [← pow_succ]; exact hz _)]
  rw [show w.r-1=2*i+1 by unfold r; omega]
  apply le_trans (neg_le_neg (defect_odd w.m w.p w.s w.n w.hp w.boundary _ _ (by omega)))
  rw [neg_mul,neg_mul,neg_neg,zero_add]
  change w.m.z^_ * w.f _ * _ ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left (w.start_high he _)
    (mul_nonneg (pow_nonneg w.m.hz _) (w.f_nn _)))
  linarith only [mul_le_of_le_one_left (mul_nonneg w.E_pos.le
    (mul_nonneg (w.f_nn (w.p*i)) (w.f_nn (w.p*i+w.p)))) (hz (2*i+1))]

end Window

end Patterns.Weighted.Strip
