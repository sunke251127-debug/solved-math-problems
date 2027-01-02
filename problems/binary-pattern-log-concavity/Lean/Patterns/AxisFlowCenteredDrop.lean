import Patterns.AxisFlowHalf

/-!
# A discrete drop bounded at the middle of a length interval

Pascal's identity expresses the drop as a sum of
the preceding order. Reflection gives the lower
estimate and monotonicity the upper one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

theorem tier_telescope (m : Model Z) (ha : Room p R n i (a+d)) (s : ℕ) :
    tier m p n i a (s+1)-tier m p n i (a+d) (s+1) =
    ∑ t ∈ range d, tier m p n i (a+t+1) s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,← ih (ha.earlier (by omega : a+d ≤ a+(d+1))),
      tier_pascal m p n i (a+d) s ha.le]
    rw [← Nat.add_assoc]
    ring

theorem tier_drop_upper (m : Model Z) (hp : 1 ≤ p)
    (hb : Room p R n i b) (hs : s ≤ R) (hl : a ≤ b) :
    tier m p n i a (s+1)-tier m p n i b (s+1) ≤
    ((b:ℝ)-a)*tier m p n i (a+1) s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [tier_telescope m hb s,Nat.cast_add,add_sub_cancel_left]
  calc
    _ ≤ ∑ _t ∈ range d, tier m p n i (a+1) s := by
      apply sum_le_sum
      intro t ht
      have := mem_range.mp ht
      exact tier_decreasing m hp (hb.earlier (by omega : a+t+1 ≤ a+d)) hs (by omega)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem tier_drop_mid (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (hb : Room p R n i b) (hc : Room p R n i c) (hs : s ≤ R)
    (hl : a ≤ b) (he : a+b+1 ≤ 2*c) :
    ((b:ℝ)-a)*tier m p n i c s ≤ tier m p n i a (s+1)-tier m p n i b (s+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [tier_telescope m hb s,Nat.cast_add,add_sub_cancel_left]
  have hh : ∑ _t ∈ range d, tier m p n i c s ≤
      ∑ t ∈ range d, tier m p n i (a+t+1) s := by
    apply reflection_le
    intro t ht
    have := mem_range.mp ht
    rw [← two_mul]
    exact midpoint_sum m hp hr hi (hb.earlier (by omega)) (hb.earlier (by omega)) hc hs (by omega)
  simpa only [sum_const,card_range,nsmul_eq_mul] using hh

end Patterns.Weighted.AxisFlow
