import Patterns.StripGeometric

/-! Sufficient inequalities for the two signs. On the positive sign
only the limiting mass matters. On the other sign use a geometric
mean lower bound on the actual row. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

namespace Window
variable (w : Window)

private theorem mass_bound (m : Model) (i : ℕ) : m.p^i ≤ mass m i := by
  induction i with
  | zero => simp [mass]
  | succ i ih =>
    have hv : 0 ≤ m.p := zero_le_one.trans m.hp
    rw [pow_succ,mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_left ih hv)
    cases i with
    | zero => simpa only [mass,mul_one] using le_add_of_nonneg_right (a:=m.p) m.hb
    | succ i =>
      rw [show mass m (i+1+1)=m.p*mass m (i+1)+m.z*mass m i by rfl]
      exact le_add_of_nonneg_right (mul_nonneg m.hz (mass_pos m i).le)

theorem C_floor : (w.p:ℝ)^w.r ≤ w.C := by
  rw [← w.width]
  exact mass_bound _ _

theorem odd_sufficient (i : ℕ) (hi : w.j=2*i+1) {A : ℝ} (ha : 0 ≤ A)
    (hb : A*w.G (w.p*i) ≤ w.B w.r) (ht : (w.n:ℝ)*w.E ≤ w.δ*A^2) : w.target := by
  apply w.negative_case (w.det_high i hi) (w.det_neg i hi)
  have hv := pow_le_pow_left₀ (mul_nonneg ha (w.G_nn _)) hb 2
  rw [mul_pow,G_sq] at hv
  linarith only [mul_le_mul_of_nonneg_left hv w.loss_pos.le,
    mul_le_mul_of_nonneg_right ht (mul_nonneg (w.f_nn (w.p*i)) (w.f_nn (w.p*i+w.p)))]

theorem length_enough {A : ℝ}
    (ht : 15*(w.p:ℝ)*((w.j:ℝ)+1)*(w.j+2)*w.E ≤ A^2) :
    (w.n:ℝ)*w.E ≤ w.δ*A^2 := by
  have hg : w.n ≤ 2*w.p*(w.j+1)*(w.j+2) :=
    w.short.le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ w.high) (by have := w.high; omega))
  have hu : (w.n:ℝ) ≤ 2*(w.p:ℝ)*(w.j+1)*(w.j+2) := by exact_mod_cast hg
  linarith only [mul_le_mul_of_nonneg_right hu w.E_pos.le,ht,
    mul_le_mul_of_nonneg_right w.loss_floor (sq_nonneg A)]

theorem even_sufficient (i : ℕ) (hi : w.j=2*i)
    (ht : 15*(w.p:ℝ)*((w.j:ℝ)+1)*(w.j+2)*w.E ≤ ((w.p:ℝ)^w.r)^2) :
    w.target := by
  apply w.positive_case (w.det_low i hi) (w.det_pos i hi)
  apply (w.length_enough ht).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w.C_floor 2) w.loss_pos.le

theorem odd_power (i : ℕ) (hi : w.j=2*i+1)
    (ht : 15*(w.p:ℝ)*((w.j:ℝ)+1)*(w.j+2)*((w.p:ℝ)+1) ≤ (((w.p:ℝ)-1)^w.j)^2) :
    w.target := by
  have hp : (3:ℝ) ≤ w.p := by exact_mod_cast w.hp
  apply w.odd_sufficient i hi (pow_nonneg (sub_nonneg.mpr (by linarith)) _) (w.odd_floor i hi)
  exact w.length_enough ((mul_le_mul_of_nonneg_left w.E_top (by positivity)).trans ht)

end Window

end Patterns.Weighted.Strip
