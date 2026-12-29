import Patterns.AxisFlowHalfSum
import Patterns.AxisFlowMinorSums
import Patterns.SwitchLaw

/-!
# A comparison row at a reduced ordinary weight

The marking weight is unchanged. A factor common to
all ordinary steps therefore alters the scaled marking
weight by its inverse square, even for an odd number of slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

def reduced (u z : ℝ) (i : ℕ) := u^i * pol (z/u^2) i

theorem reduced_pos {u z : ℝ} (hu : 0 < u) (hz : 0 ≤ z) (i : ℕ) :
    0 < reduced u z i :=
  mul_pos (pow_pos hu _) (pol_pos (by positivity) _)

theorem reduced_zero (u z : ℝ) : reduced u z 0 = 1 := by simp [reduced,pol]

theorem reduced_one (u z : ℝ) : reduced u z 1 = u := by simp [reduced,pol]

theorem reduced_step {u : ℝ} (hu : 0 < u) (z : ℝ) (i : ℕ) :
    reduced u z (i+2) = u*reduced u z (i+1) + z*reduced u z i := by
  unfold reduced
  rw [pol,pow_add u i 2,pow_succ u i]
  field_simp

theorem reduced_loss {u : ℝ} (hu : 0 < u) {z : ℝ} (hz : 0 ≤ z) (i : ℕ) :
    loss i (z/u^2) * reduced u z i ^ 2 = z^i := by
  have he : 0 ≤ z/u^2 := div_nonneg hz (sq_nonneg _)
  have hh := pol_pos he i
  rw [loss,reduced,mul_pow,div_pow,show (u^2)^i = (u^i)^2 by rw [← pow_mul,← pow_mul,Nat.mul_comm]]
  field_simp

theorem deep_single_lower (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n (i+1) a) (hs : s ≤ R) (hc : Half p n (i+1) a s)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ b, DeepRoom p R n i b → Half p n i b s →
      A*tier m p n 0 (b+i*p/2) s ≤ tier m p n i b s) :
    (p:ℝ)*keep n s*A*tier m p n 0 (a+(i+1)*p/2) s ≤ walk m p n i a s := by
  have hl := mul_le_mul_of_nonneg_left (deep_rounded_sum m hp hr ha hs hc) hA
  have hu : A*(∑ t ∈ range p, tier m p n 0 (a+t+1+i*p/2) s) ≤ walk m p n i a s := by
    rw [mul_sum,walk]
    apply sum_le_sum
    intro t ht
    have hh := mem_range.mp ht
    exact h _ (ha.step (by omega)) (hc.step (by omega))
  linarith only [hl,hu]

theorem single_lower (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) (hc : Half p n (i+1) a s)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ b, Room p R n i b → Half p n i b s →
      A*tier m p n 0 (b+i*p/2) s ≤ tier m p n i b s) :
    (p:ℝ)*keep n s*A*tier m p n 0 (a+(i+1)*p/2) s ≤ walk m p n i a s :=
  deep_single_lower m (by omega) hr (ha.deep hp) hs hc hA (fun b hb => h b hb.basic)

end Patterns.Weighted.AxisFlow
