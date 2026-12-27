import Patterns.AxisFlowTwinRows
import Patterns.AxisFlowBoost

/-!
# Cassini comparison at the actual activity

The two endpoints bounding the residual have the
same midpoint as the odd row. The midpoint may be
a half-integer. Its two values enter symmetrically.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

theorem twin_residual (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n (2*j+1) a) (hs : s ≤ R) :
    tier m p n 0 (a+j*p) s*tier m p n 0 (a+j*p+p) s ≤
    twin m p n a s ((2*j+1)*p)^2 := by
  have he : (2*j+1)*p = 2*(j*p)+p := by ring
  have hb := ha.last (by omega : a+j*p+(p+1)/2+p/2 ≤ a+(2*j+1)*p)
  have hh := (balance (a:=a+j*p) (b:=a+j*p+(p+1)/2) (d:=p/2)
    m hp hr (Nat.zero_le _) hb hs (by omega)).2
  rw [show a+j*p+(p+1)/2+p/2=a+j*p+p by omega] at hh
  rw [twin,show a+(2*j+1)*p/2=a+j*p+p/2 by omega,
    show a+((2*j+1)*p+1)/2=a+j*p+(p+1)/2 by omega]
  linarith only [hh,sq_nonneg (tier m p n 0 (a+j*p+p/2) s - tier m p n 0 (a+j*p+(p+1)/2) s)]

theorem twin_boost (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j ≤ R) (ha : Room p R n (2*j+2) a) (hs : s ≤ R)
    (hc : Compensated p n s) :
    tier m p n (2*j) a s * tier m p n (2*j+2) a s ≤
    (1 + loss (2*j+1) (m.z/(p:ℝ)^2)) * tier m p n (2*j+1) a s ^ 2 := by
  have hp' : 1 ≤ p := by omega
  have hu : 0 < (p:ℝ) := by positivity
  have hb := ha.fewer (by omega : 2*j+1 ≤ 2*j+2)
  have hl := cassini_odd m hp hr hi ha hs
  have he := mul_le_mul_of_nonneg_left (twin_residual m hp hr hb hs)
    (pow_nonneg m.hz (2*j+1))
  have ht := twin_nn m hp' (hb.last (le_rfl : a+(2*j+1)*p ≤ a+(2*j+1)*p)) hs
  have hw := mul_self_le_mul_self (mul_nonneg (reduced_pos hu m.hz _).le ht)
    (twin_rows m hp hr hb hs hc)
  have hx : 0 ≤ loss (2*j+1) (m.z/(p:ℝ)^2) := by
    have := m.hz
    unfold loss
    positivity
  have hf := mul_le_mul_of_nonneg_left hw hx
  rw [← sq,← sq,mul_pow (reduced _ _ _) _ 2,← mul_assoc,reduced_loss hu m.hz] at hf
  rw [deltaRow] at hl
  linarith only [hl,he,hf]

end Patterns.Weighted.AxisFlow
