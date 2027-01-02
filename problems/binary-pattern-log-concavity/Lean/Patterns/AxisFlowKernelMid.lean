import Patterns.AxisFlowKernelZero

/-!
# Two central differences of the truncated binomial

The additive comparison is valid for positive orders.
Use it on the reflected drop before summing the
quadratic contribution of a symmetric pair.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p n i j a b c s d u v h l t : ℕ}

theorem base_mid (m : Model Z) (p n : ℕ) (hs : 1 ≤ s) (h : a+b ≤ 2*c) :
    2*tier m p n 0 c s ≤ tier m p n 0 a s + tier m p n 0 b s := by
  wlog hab : a ≤ b generalizing a b
  · rw [add_comm]
    exact this (by omega) (by omega)
  let d := (b-a)/2
  have hd : a+d ≤ b-d := by unfold d; omega
  have hl := (base_balance m p n hs hd).1
  rw [show b-d+d=b by omega] at hl
  have hn := base_mono m p n s (by unfold d; omega : a+d ≤ c)
  have hu := base_mono m p n s (by unfold d; omega : b-d ≤ c)
  linarith only [hn,hu,hl]

theorem base_sum (m : Model Z) (p n a d s : ℕ) :
    tier m p n 0 a (s+1)-tier m p n 0 (a+d) (s+1) =
    ∑ t ∈ range d, tier m p n 0 (a+t+1) s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,← ih,base_step m p n (a+d) s,← Nat.add_assoc]
    ring

theorem base_upper (m : Model Z) (p n s : ℕ) (hl : a ≤ b) :
    tier m p n 0 a (s+1)-tier m p n 0 b (s+1) ≤
    ((b:ℝ)-a)*tier m p n 0 (a+1) s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [base_sum,Nat.cast_add,add_sub_cancel_left]
  calc
    _ ≤ ∑ _t ∈ range d, tier m p n 0 (a+1) s := by
      apply sum_le_sum
      intro t _
      exact base_mono m p n s (by omega)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem base_lower (m : Model Z) (p n : ℕ) (hs : 1 ≤ s)
    (hl : a ≤ b) (he : a+b+1 ≤ 2*c) :
    ((b:ℝ)-a)*tier m p n 0 c s ≤ tier m p n 0 a (s+1)-tier m p n 0 b (s+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [base_sum,Nat.cast_add,add_sub_cancel_left]
  have hh : ∑ _t ∈ range d, tier m p n 0 c s ≤
      ∑ t ∈ range d, tier m p n 0 (a+t+1) s := by
    apply reflection_le
    intro t ht
    have := mem_range.mp ht
    rw [← two_mul]
    exact base_mid m p n hs (by omega)
  simpa only [sum_const,card_range,nsmul_eq_mul] using hh

end Patterns.Weighted.AxisFlow
