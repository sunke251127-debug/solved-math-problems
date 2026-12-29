import Patterns.AxisFlowPackFiveJoinRight
import Patterns.AxisFlowPackFiveEdges

/-!
# The short polynomial comparison for all integer lengths

The cones cover 2t ≤ 5x, where x is q−1. The remaining three
lines use the parity of x. No upper bound on the unused slots,
hit counts, or residual length is imposed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {e : ℕ} {b c : ℝ}

theorem covered {x t : ℕ} (he : e ≤ 3) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 2*t ≤ 5*x+3) : covers e x b c t := by
  rcases le_or_gt (2*t) (5*x) with h|h
  · have hl : 2*(t:ℝ) ≤ 5*x := by exact_mod_cast h
    have hh := cones he (show 0 ≤ (x:ℝ)-2*(t/5:ℝ) by linarith only [hl]) hb hc
      (show 0 ≤ (t:ℝ)/5 by positivity)
    rwa [sub_add_cancel,show 5*((t:ℝ)/5) = t by ring] at hh
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (x=2*n+1 ∧ t=5*n+3) ∨ (x=2*n ∧ t=5*n+1) ∨
      (x=2*n+1 ∧ t=5*n+4) := ⟨x/2,by omega⟩
  left
  rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · push_cast
    rw [show 1+(2*(n:ℝ)+1)=2+2*n by ring]
    exact strip1 (Nat.cast_nonneg _) hb hc (Nat.cast_nonneg _)
  · push_cast
    exact strip2 (Nat.cast_nonneg _) hb hc (Nat.cast_nonneg _)
  · push_cast
    rw [show 1+(2*(n:ℝ)+1)=2+2*n by ring]
    exact strip3 (Nat.cast_nonneg _) hb hc (Nat.cast_nonneg _)

end FiveCheck
end Patterns.Weighted.AxisFlow
