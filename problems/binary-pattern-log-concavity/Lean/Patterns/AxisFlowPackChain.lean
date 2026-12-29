import Patterns.AxisFlowPackCover

/-!
# Checking a chain of half-open intervals

Each triple records the numerator and denominator of
the next endpoint and the bit width of the current
test. A positive numerator with zero denominator denotes
the final ray. The induction carries the lower bound
forward whenever the strict upper bound fails.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {p : ℕ} {g : ℝ}

structure Cut where
  upper : ℕ
  den : ℕ
  bits : ℕ

def chain (p a b : ℕ) : List Cut → Bool
  | [] => false
  | h::hs => test p a b h.upper h.den h.bits &&
    (if h.den = 0 then decide (0 < h.upper) else chain p h.upper h.den hs)

theorem chain_cover {a b : ℕ} {cs : List Cut} (hb : 0 < b)
    (hl : (a:ℝ) ≤ b*g) (ht : chain p a b cs = true) : Covered p g := by
  induction cs generalizing a b with
  | nil => simp [chain] at ht
  | cons h hs ih =>
    rw [chain,Bool.and_eq_true] at ht
    obtain ⟨h₁,h₂⟩ := ht
    by_cases hr : (h.den:ℝ)*g < h.upper
    · exact cover h₁ hb hl hr
    by_cases he : h.den = 0
    · rw [if_pos he,decide_eq_true_eq] at h₂
      exfalso
      apply hr
      rw [he,Nat.cast_zero,zero_mul]
      exact Nat.cast_pos.mpr h₂
    rw [if_neg he] at h₂
    exact ih (Nat.pos_of_ne_zero he) (le_of_not_gt hr) h₂

theorem from_zero (p : ℕ) (cs : List Cut) (hg : 0 ≤ g)
    (ht : chain p 0 1 cs = true) : Covered p g :=
  chain_cover (by decide : 0 < 1) (by simpa using hg) ht

end Packed
end Patterns.Weighted.AxisFlow
