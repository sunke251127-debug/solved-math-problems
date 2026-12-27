import Patterns.AxisFlowInterior

/-!
# The last offset in the single-tile sum

At the unmatched endpoint the loss is bounded by
the two distances times a single Pascal difference.
The two distances sum to p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

theorem last_offset (m : Model Z) (hp : 4 ≤ p)
    (hb : Room p R n 0 (a+p)) (hs : s+1 ≤ R) (he : u+v=p) (hu : u ≤ v) (hv : v ≤ u+1) :
    tier m p n 0 (a+u) (s+2) + tier m p n 0 (a+v) (s+2) ≤
      2*tier m p n 0 (a+p) (s+2) + (p:ℝ)*tier m p n 0 (a+u+1) (s+1) := by
  have hp' : 1 ≤ p := by omega
  have hl := tier_drop_upper m hp' hb hs (by omega : a+u ≤ a+p)
  have hr := tier_drop_upper m hp' hb hs (by omega : a+v ≤ a+p)
  have hh : tier m p n 0 (a+v+1) (s+1) ≤ tier m p n 0 (a+u+1) (s+1) := by
    exact tier_decreasing m hp' (hb.earlier (by omega : a+v+1 ≤ a+p)) hs (by omega)
  have he' : (p:ℝ) = u+v := by exact_mod_cast he.symm
  push_cast at hl hr
  rw [he'] at hl hr ⊢
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) u)]

end Patterns.Weighted.AxisFlow
