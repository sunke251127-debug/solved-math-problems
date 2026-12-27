import Patterns.AxisFlowTransferCounts
import Patterns.AxisFlowStepCost

/-!
# A cost of 25 for moving a dimer to the left

This bound holds at every width at least 55.
When the upper neighbor has no ordinary tiles the
smaller power bound replaces the placement saving.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p s r q w t v d i j : ℕ} {x E : ℝ}

theorem transfer (hp : 55 ≤ p) (hi : i ≤ j) (hv : v ≤ t) (hs : q ≤ s+3)
    (hd : d*(p-2) ≤ t)
    (hw : (w = 0 ∧ q ≤ 2*d) ∨ (2*(w+1) ≤ q+1 ∧ q ≤ 3*d)) :
    piece p s (q+1) i (t+p) * piece p (s+2) w (j+1) v ≤
    25*(piece p (s+1) q (i+1) t * piece p (s+1) (w+1) j (v+p)) := by
  let x := (q:ℝ)/(t+1)
  have hx : 0 ≤ x := by unfold x; positivity
  have hq : (q:ℝ) ≤ x*(t+1) := by
    unfold x
    exact (div_mul_cancel₀ _ (by positivity)).ge
  have hn : (1:ℕ) ≤ p := by omega
  rcases hw with ⟨rfl,h⟩|⟨h',h⟩
  · have he : 8*p*x ≤ 17 := by
      unfold x
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      have ht : 8*p*q ≤ 17*(t+1) := by
        have hf := Nat.mul_le_mul_right d (show 16*p ≤ 17*(p-2) by omega)
        nlinarith only [Nat.mul_le_mul_left (8*p) h,hf,hd]
      exact_mod_cast ht
    apply transfer_cost hn hi hv hs hx hq (cost_10 hx hn he)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) q]
  have he : 8*p*x ≤ 25 := by
    unfold x
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have ht : 8*p*q ≤ 25*(t+1) := by
      have hf := Nat.mul_le_mul_right d (show 24*p ≤ 25*(p-2) by omega)
      nlinarith only [Nat.mul_le_mul_left (8*p) h,hf,hd]
    exact_mod_cast ht
  apply transfer_cost hn hi hv hs hx hq (cost_25 hx hn he)
  have hr : 2*((w:ℝ)+1) ≤ q+1 := by exact_mod_cast h'
  linarith only [hr]

end Patterns.Weighted.AxisFlow
