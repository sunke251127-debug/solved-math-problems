import Patterns.AxisFlowDescentLong
import Patterns.AxisFlowRetention

/-!
# Two estimates on the ordinary contribution

The single-step sum is bounded between two fixed
multiples of the unshifted row. Dropping all other
terms preserves the lower estimate for every slot.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem deep_walk_bounds (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n (i+1) a) (hs : s ≤ R) :
    3*(p:ℝ)/7*tier m p n i a s ≤ walk m p n i a s ∧
    walk m p n i a s ≤ (p:ℝ)*tier m p n i a s := by
  have h (t : ℕ) (ht : t ∈ range p) :
      3/7*tier m p n i a s ≤ tier m p n i (a+t+1) s ∧
      tier m p n i (a+t+1) s ≤ tier m p n i a s := by
    have hb := ha.step (by have := mem_range.mp ht; omega : a+(t+1) ≤ a+p)
    have he := deep_retained_mass m hp hr hi hb hs (mem_range.mp ht)
    rw [Nat.add_assoc]
    exact ⟨by linarith only [he],tier_mono m (by omega) hb.basic (by omega)⟩
  have hl := sum_le_sum (fun t ht => (h t ht).1)
  have hu := sum_le_sum (fun t ht => (h t ht).2)
  simp only [sum_const,card_range,nsmul_eq_mul] at hl hu
  exact ⟨by unfold walk; linarith only [hl],hu⟩

theorem walk_bounds (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) :
    3*(p:ℝ)/7*tier m p n i a s ≤ walk m p n i a s ∧
    walk m p n i a s ≤ (p:ℝ)*tier m p n i a s :=
  deep_walk_bounds m (by omega) hr hi (ha.deep hp) hs

theorem ordinary_le (m : Model Z) (hp : 4 ≤ p)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) :
    walk m p n i a s ≤ tier m p n (i+1) a s := by
  have hp' : 1 ≤ p := by omega
  cases i with
  | zero =>
    rw [expand_one]
    exact le_add_of_nonneg_right (mul_nonneg m.hb
      (tier_pos m hp' (ha.fewer (by decide : 0 ≤ 1)) (by omega)).le)
  | succ i =>
    rw [expand_two]
    exact le_add_of_nonneg_right (mul_nonneg m.hz
      (tier_pos m hp' ((ha.step le_rfl).fewer (by omega : i ≤ i+1)) (by omega)).le)

theorem ordinary_mass (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i a) (hs : s ≤ R) :
    (3*(p:ℝ)/7)^i*tier m p n 0 a s ≤ tier m p n i a s := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i ≤ R := by omega
    have hx := ih hi' (ha.fewer (by omega : i ≤ i+1))
    have ht := (walk_bounds m hp hr hi' ha hs).1.trans (ordinary_le m hp ha hs)
    rw [pow_succ',mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) ht

end Patterns.Weighted.AxisFlow
