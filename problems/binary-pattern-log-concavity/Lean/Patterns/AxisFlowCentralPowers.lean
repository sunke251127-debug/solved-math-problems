import Patterns.AxisFlowCentralEdge

/-!
# Growth of the equal-order middle row in even parity

At most five squared widths of activity leave
a factor of at least 6/5 per slot relative to
the endpoint. The normalization costs only a quadratic.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem sixth_power (hi : 128 ≤ i) : 5*((i:ℝ)+1)*(i+3) ≤ (6/5)^i := by
  induction i,hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have ht : (128:ℝ) ≤ i := by exact_mod_cast hi
    rw [Nat.cast_succ,pow_succ]
    linarith only [ht,ih,sq_nonneg ((i:ℝ)-128)]

theorem even_power (hi : 128 ≤ i) (hz : 0 ≤ z) (hu : z ≤ 5*x^2) :
    ((i:ℝ)+1)*(i+3)*(z^i*(5*x^2)) ≤ (x^2+z)^(i+1) := by
  have hh : 6/5*z ≤ x^2+z := by linarith only [hu]
  have he := mul_le_mul_of_nonneg_right (sixth_power hi) (pow_nonneg hz i)
  rw [← mul_pow] at he
  have ht := he.trans (pow_le_pow_left₀ (by positivity) hh i)
  rw [pow_succ (x^2+z) i]
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg x),
    mul_nonneg (pow_nonneg (by positivity : 0 ≤ x^2+z) i) hz]

theorem reduced_grows (hx : 0 < x) (hz : 0 ≤ z) (i : ℕ) :
    x*reduced x z i ≤ reduced x z (i+1) := by
  cases i with
  | zero => rw [reduced_zero,reduced_one,mul_one]
  | succ i =>
    rw [reduced_step hx]
    exact le_add_of_nonneg_right (mul_nonneg hz (reduced_pos hx hz _).le)

theorem reduced_pairs (hx : 0 < x) (hz : 0 ≤ z) (i : ℕ) :
    (x^2+z)^i ≤ reduced x z (2*i) := by
  induction i with
  | zero => simp [reduced_zero]
  | succ i ih =>
    rw [pow_succ',Nat.mul_succ,reduced_step hx]
    apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [add_mul,sq,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (reduced_grows hx hz _) hx.le) le_rfl

theorem Central.middle_square (h : Central p n (2*j+2) s) (m : Model Z) :
    ((p:ℝ)^2+m.z)^(2*j+2)*tier m p n 0 (0+j*p+p) s^2 ≤
    tier m p n (2*j+2) 0 s^2 := by
  have hs := h.order
  have hp := h.width
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht := midpoint_lower m (by omega : 4 ≤ p) (by omega : 3 ≤ s) (2*j+2) 0 h.paid
  have hh : twin m p n 0 s ((2*j+2)*p) = tier m p n 0 (0+j*p+p) s := by
    rw [twin,show (2*j+2)*p=2*(j*p+p) by ring,show 2*(j*p+p)/2=j*p+p by omega,
      show (2*(j*p+p)+1)/2=j*p+p by omega,← Nat.add_assoc]
    ring
  rw [hh] at ht
  have hf := base_nn m p n (0+j*p+p) s
  have hu := reduced_pairs hp' m.hz (j+1)
  rw [Nat.mul_succ] at hu
  have he := (mul_le_mul_of_nonneg_right hu hf).trans ht
  have hz := m.hz
  have hw := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,← pow_mul,show (j+1)*2=2*j+2 by omega] at hw
  exact hw

end Patterns.Weighted.AxisFlow
