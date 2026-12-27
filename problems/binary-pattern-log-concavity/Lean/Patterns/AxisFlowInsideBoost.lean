import Patterns.AxisFlowKernelRows
import Patterns.AxisFlowInsideDescent

/-!
# The odd comparison at the original activity

The price of the negative endpoint after Cassini
descent is exactly covered by the odd reference.
No boundary or activity upper bound is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {Z : ℝ} {p n i j a b c s d u v h l t : ℕ}

theorem base_residual (m : Model Z) (p n a j : ℕ) (hs : 1 ≤ s) :
    tier m p n 0 (a+j*p) s*tier m p n 0 (a+j*p+p) s ≤
    twin m p n a s ((2*j+1)*p)^2 := by
  have he : (2*j+1)*p = 2*(j*p)+p := by ring
  have hh := (base_balance (a:=a+j*p) (b:=a+j*p+(p+1)/2) (d:=p/2)
    m p n hs (by omega)).2
  rw [show a+j*p+(p+1)/2+p/2=a+j*p+p by omega] at hh
  rw [twin,show a+(2*j+1)*p/2=a+j*p+p/2 by omega,
    show a+((2*j+1)*p+1)/2=a+j*p+(p+1)/2 by omega]
  linarith only [hh,sq_nonneg (tier m p n 0 (a+j*p+p/2) s - tier m p n 0 (a+j*p+(p+1)/2) s)]

theorem Inside.boost (h : Inside p n (2*j+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : 2*j+1 ≤ s+2)
    (hc : Compensated p n s) :
    tier m p n (2*j) a s * tier m p n (2*j+2) a s ≤
    (1 + loss (2*j+1) (m.z/(p:ℝ)^2)) * tier m p n (2*j+1) a s ^ 2 := by
  have hp' : 1 ≤ p := by omega
  have hu : 0 < (p:ℝ) := by positivity
  have hl := h.delta_odd m hp hs hi
  have he := mul_le_mul_of_nonneg_left (base_residual m p n a j (by omega : 1 ≤ s))
    (pow_nonneg m.hz (2*j+1))
  have ht : 0 ≤ twin m p n a s ((2*j+1)*p) :=
    div_nonneg (add_nonneg (base_nn m p n _ s) (base_nn m p n _ s)) (by norm_num)
  have hw := mul_self_le_mul_self (mul_nonneg (reduced_pos hu m.hz _).le ht)
    (midpoint_lower m (by omega) (by omega) (2*j+1) a hc)
  have hx : 0 ≤ loss (2*j+1) (m.z/(p:ℝ)^2) := by
    have := m.hz
    unfold loss
    positivity
  have hf := mul_le_mul_of_nonneg_left hw hx
  rw [← sq,← sq,mul_pow (reduced _ _ _) _ 2,← mul_assoc,reduced_loss hu m.hz] at hf
  rw [deltaRow] at hl
  linarith only [hl,he,hf]

end Patterns.Weighted.AxisFlow
