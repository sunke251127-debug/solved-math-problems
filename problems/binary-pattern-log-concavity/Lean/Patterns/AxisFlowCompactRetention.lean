import Patterns.AxisFlowCompactBoundary

/-!
# Normalizing the midpoint mass

With the same shift in numerator and denominator,
the ratio of the residual double-step term to the
squared row is bounded by the comparison loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ} {x y z u v : ℝ}

theorem deep_retention (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n i a) (hs : s ≤ R) (hc : Half p n i a s)
    (hk : 0 < keep n s) :
    m.z^i * tier m p n 0 (a+i*p/2) s ^ 2 ≤
      loss i (m.z/((p:ℝ)*keep n s)^2) * tier m p n i a s ^ 2 := by
  have hp' : 1 ≤ p := by omega
  have hu : 0 < (p:ℝ)*keep n s := by positivity
  have ht := deep_pos m hp' (ha.last (by omega : a+i*p/2 ≤ a+i*p)) (by omega : s ≤ 2*R)
  have hw := pow_le_pow_left₀ (mul_nonneg (reduced_pos hu m.hz _).le ht.le)
    (deep_rounded m hp hr ha hs hc hk) 2
  have hx : 0 ≤ loss i (m.z/((p:ℝ)*keep n s)^2) := by
    have := m.hz
    unfold loss
    positivity
  have hf := mul_le_mul_of_nonneg_left hw hx
  rw [mul_pow (reduced _ _ _) _ 2,← mul_assoc,reduced_loss hu m.hz] at hf
  exact hf

theorem compact_retention (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n i a) (hs : s ≤ R) (hc : Half p n i a s)
    (hk : 0 < keep n s) :
    m.z^i * tier m p n 0 (a+i*p/2) s ^ 2 ≤
      loss i (m.z/((p:ℝ)*keep n s)^2) * tier m p n i a s ^ 2 :=
  deep_retention m (by omega) hr (ha.deep hp) hs hc hk

theorem deep_allowance (hi : 1000000000000000000 ≤ i)
    (hx : 0 ≤ x) (hu : x ≤ 3000000) :
    128*loss i x ≤ 1/((i:ℝ)*(i+2)) := by
  have hp : 0 < i := by omega
  have he : 0 ≤ loss i x := by unfold loss; positivity
  rw [le_div_iff₀ (by positivity)]
  linarith only [he,extended_loss hi hx hu]

theorem compact_allowance (hi : 1000000000000000000 ≤ i)
    (hx : 0 ≤ x) (hu : x ≤ 1530650) :
    128*loss i x ≤ 1/((i:ℝ)*(i+2)) :=
  deep_allowance hi hx (hu.trans (by norm_num))

end Patterns.Weighted.AxisFlow
