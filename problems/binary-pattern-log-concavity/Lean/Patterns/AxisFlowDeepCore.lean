import Patterns.AxisFlowDeepRoom

/-!
# Mean and variance with extra length reserved

The variance increment depends on the physical
width. Only the lower bound on the free mean uses
the extra length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem deep_pos (m : Model Z) (hp : 1 ≤ p) (h : DeepRoom p R n i a)
    (hs : s ≤ 2*R) : 0 < tier m p n i a s := tier_pos m hp h.basic hs

theorem deep_mass (m : Model Z) (h : DeepRoom p R n i a) :
    tier m p n i a 0 = weightSum m p i := tier_mass m h.basic

theorem deep_mean (m : Model Z) (hp : 1 ≤ p) (h : DeepRoom p R n 0 a) (hs : s ≤ 2*R) :
    freeMean (tier m p n 0 a) s = ((n-a:ℕ):ℝ)-s := empty_mean m hp h.basic hs

def DeepCore (m : Model Z) (p R n i : ℕ) : Prop :=
  ∀ ⦃a s⦄, DeepRoom p R n i a → s ≤ R →
    (R:ℝ)*(2*((max p 4:ℕ):ℝ)-1) ≤ freeMean (tier m p n i a) s ∧
    0 ≤ spread (tier m p n i a) s ∧
    spread (tier m p n i a) s ≤ (i:ℝ)*p^2/4

def DeepExtension (m : Model Z) (p R n i : ℕ) : Prop :=
  ∀ ⦃a s⦄, DeepRoom p R n (i+1) a → s ≤ R →
    Panel s (freeMean (tier m p n i (a+p)) s) (freeMean (tier m p n i a) s)
      (((i:ℝ)+1)*p^2/4) (tier m p n (i+1) a)

theorem deep_floor (p R : ℕ) :
    7/4*(R:ℝ)*p ≤ (R:ℝ)*(2*((max p 4:ℕ):ℝ)-1) := by
  have h : (p:ℝ) ≤ ((max p 4:ℕ):ℝ) := by exact_mod_cast le_max_left p 4
  have k : (4:ℝ) ≤ ((max p 4:ℕ):ℝ) := by exact_mod_cast le_max_right p 4
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) R)]

end Patterns.Weighted.AxisFlow
