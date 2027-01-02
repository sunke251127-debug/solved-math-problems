import Patterns.AxisFlowRounded
import Patterns.AxisFlowDescentLong

/-!
# The odd Cassini residual as a shifted loss

Only the normalized activity in the odd reference
polynomial changes. The two endpoints of the residual
are paired around the rounded cost in the central row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem deep_residual_pair (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n (2*j+1) a) (hs : s ≤ R) :
    tier m p n 0 (a+j*p) s*tier m p n 0 (a+j*p+p) s ≤
    tier m p n 0 (a+(2*j+1)*p/2) s ^ 2 := by
  have ht : (2*j+1)*p=2*(j*p)+p := by ring
  exact deep_midpoint_product m hp hr (Nat.zero_le _) (ha.last (by omega)) hs
    (by omega) (by omega)

theorem residual_pair (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n (2*j+1) a) (hs : s ≤ R) :
    tier m p n 0 (a+j*p) s*tier m p n 0 (a+j*p+p) s ≤
    tier m p n 0 (a+(2*j+1)*p/2) s ^ 2 :=
  deep_residual_pair m (by omega) hr (ha.deep hp) hs

theorem deep_odd_boost (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j ≤ R) (ha : DeepRoom p R n (2*j+2) a) (hs : s ≤ R)
    (hc : Half p n (2*j+1) a s) (hk : 0 < keep n s) :
    tier m p n (2*j) a s * tier m p n (2*j+2) a s ≤
    (1 + loss (2*j+1) (m.z/((p:ℝ)*keep n s)^2)) * tier m p n (2*j+1) a s ^ 2 := by
  have hp' : 1 ≤ p := by omega
  have hb := ha.fewer (by omega : 2*j+1 ≤ 2*j+2)
  have hl := deep_cassini_odd m hp hr hi ha hs
  have he := mul_le_mul_of_nonneg_left (deep_residual_pair m hp hr hb hs)
    (pow_nonneg m.hz (2*j+1))
  have hu : 0 < (p:ℝ)*keep n s := by positivity
  have ht := deep_pos m hp' (hb.last (by omega : a+(2*j+1)*p/2 ≤ a+(2*j+1)*p))
    (show s ≤ 2*R by omega)
  have hw := mul_self_le_mul_self (mul_nonneg (reduced_pos hu m.hz _).le ht.le)
    (deep_rounded m hp hr hb hs hc hk)
  have hx : 0 ≤ loss (2*j+1) (m.z/((p:ℝ)*keep n s)^2) := by
    have := m.hz
    unfold loss
    positivity
  have hf := mul_le_mul_of_nonneg_left hw hx
  rw [← sq,← sq,mul_pow (reduced _ _ _) _ 2,← mul_assoc,reduced_loss hu m.hz] at hf
  rw [deltaRow] at hl
  linarith only [hl,he,hf]

theorem odd_boost (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j ≤ R) (ha : Room p R n (2*j+2) a) (hs : s ≤ R)
    (hc : Half p n (2*j+1) a s) (hk : 0 < keep n s) :
    tier m p n (2*j) a s * tier m p n (2*j+2) a s ≤
    (1 + loss (2*j+1) (m.z/((p:ℝ)*keep n s)^2)) * tier m p n (2*j+1) a s ^ 2 :=
  deep_odd_boost m (by omega) hr hi (ha.deep hp) hs hc hk

end Patterns.Weighted.AxisFlow
