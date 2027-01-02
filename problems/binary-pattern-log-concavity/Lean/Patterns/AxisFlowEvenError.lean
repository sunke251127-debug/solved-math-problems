import Patterns.AxisFlowBoundaryMass

/-!
# Removing the remaining even boundary error

A possibly negative even determinant needs only a
crude lower bound with the same binomial row at offset a.
All factors multiplying the boundary term are nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem even_error (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j+1 ≤ R) (ha : Room p R n (2*j+3) a) (hs : s ≤ R)
    (hm : m.boundary ≤ 1) :
    -((3*(p:ℝ))^(2*j+2) * tier m p n 0 a s ^ 2) ≤ deltaRow m p n (2*j+1) a s := by
  by_cases hz : 3*(p:ℝ) ≤ m.z
  · exact le_trans (neg_nonpos.mpr (by positivity)) (even_order m hp hr hi ha hs hm (.inr hz))
  have hp' : 1 ≤ p := by omega
  have hp'' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hb := (show Room p R n (3+2*j) a by rw [Nat.add_comm]; exact ha).jump
  have hc := hb.fewer (by decide : 1 ≤ 3)
  have hd := hc.step le_rfl
  have hf := tier_pos m hp' hd (show s ≤ 2*R by omega)
  have hg := tier_pos m hp' hc (show s ≤ 2*R by omega)
  have ht := tier_pos m hp' (ha.fewer (Nat.zero_le _)) (show s ≤ 2*R by omega)
  have hl := tier_mono m hp' (hc.fewer (Nat.zero_le _)) (show s ≤ 2*R by omega)
  have hu : tier m p n 0 (a+j*p+p) s ≤ tier m p n 0 a s := by
    rw [Nat.add_assoc] at hd ⊢
    exact tier_mono m hp' hd (by omega)
  have hx : m.boundary*tier m p n 1 (a+j*p) s ≤ 3*(p:ℝ)*tier m p n 0 a s := by
    apply le_trans (boundary_le m hp hr hc hs hm)
    exact mul_le_mul (by linarith) hl (tier_pos m hp' (hc.fewer (Nat.zero_le _))
      (by omega)).le (by positivity)
  have he := mul_le_mul (pow_le_pow_left₀ m.hz (lt_of_not_ge hz).le (2*j+1)) hu
    hf.le (by positivity)
  have hh := mul_le_mul he hx (mul_nonneg m.hb hg.le) (by positivity)
  have hw := mul_nonneg (pow_nonneg m.hz (2*j+2)) (sq_nonneg (tier m p n 0 (a+j*p+p) s))
  have hv := cassini_even m hp hr hi ha hs
  rw [pow_succ,pow_succ] at hw
  rw [pow_succ m.z (2*j),pow_succ (3*(p:ℝ)) (2*j)] at hh
  rw [pow_succ,pow_succ]
  linarith only [hv,hw,hh]

end Patterns.Weighted.AxisFlow
