import Patterns.AxisFlowDeepCore

/-!
# Compatibility with the original slope bounds

The original core and panel statements are preserved
at every width where they were used in the long-row
comparison. Both conversions leave the measured row
and all its moments unchanged.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem DeepCore.basic (h : DeepCore m p R n i) (hp : 4 ≤ p) : Core m p R n i := by
  intro a s ha hs
  simpa only [max_eq_left hp] using h (ha.deep hp) hs

theorem Core.deep (h : Core m p R n i) (hp : 4 ≤ p) : DeepCore m p R n i := by
  intro a s ha hs
  rw [max_eq_left hp]
  exact h ha.basic hs

theorem DeepExtension.basic (h : DeepExtension m p R n i) (hp : 4 ≤ p) :
    Extension m p R n i := by
  intro a s ha hs
  exact h (ha.deep hp) hs

theorem Extension.deep (h : Extension m p R n i) : DeepExtension m p R n i := by
  intro a s ha hs
  exact h ha.basic hs

theorem DeepExtension.bounds (h : DeepExtension m p R n i) (hp : 1 ≤ p)
    (ha : DeepRoom p R n (i+1) a) (hs : s ≤ R) :
    freeMean (tier m p n i (a+p)) s ≤ freeMean (tier m p n (i+1) a) s ∧
    freeMean (tier m p n (i+1) a) s ≤ freeMean (tier m p n i a) s :=
  (h ha hs).mean (deep_pos m hp ha (by omega))

end Patterns.Weighted.AxisFlow
