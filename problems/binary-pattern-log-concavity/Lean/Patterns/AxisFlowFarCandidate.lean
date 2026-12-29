import Patterns.AxisFlowCompactReduction

/-!
# The remaining high-weight candidate

The starting width is distinct from the actual
width. Keep both the original reference and its
positive part available in this branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

structure FarCandidate (P K : ℕ) (c : Center) (z x b : ℝ) : Prop where
  cutoff : 1000000000000000000 ≤ K
  fits : c.fits P K
  data : PulseData c z x b
  negative : pulseArea c z x b < 0
  first : 0 < firstCoeff P (firstOddAtLeast K) z
  threshold : b=max (reference P K z) 0
  obstacle : remoteObstacle P K c z
  long : LongWord c → remoteLong P K c z
  space : spaced c z x 10000000000000 3000000000000
  margin : b+1/60 < Density.profile c.p x z

theorem far_needed (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ (c : Center) (z x b : ℝ), FarCandidate P K c z x b := by
  obtain ⟨c,z,x,b,hf,hd,ha,he,ht,ho,hl,hs,hm⟩ := remote_only hp hk hn
  exact ⟨c,z,x,b,hk,hf,hd,ha,he,ht,ho,hl,hs,hm⟩

theorem FarCandidate.region (h : FarCandidate P K c z x b) : remoteRegion P K z :=
  h.obstacle.2.1

theorem FarCandidate.width (h : FarCandidate P K c z x b) : 18 ≤ c.p :=
  h.obstacle.2.2.1

theorem FarCandidate.height (h : FarCandidate P K c z x b) :
    1/60 < Density.profile c.p x z := by
  linarith only [h.margin,h.data.floor]

theorem FarCandidate.activity (h : FarCandidate P K c z x b) :
    z ≤ 4*(K:ℝ)^2 :=
  remote_quadratic (h.fits.1.trans h.data.small) h.cutoff le_rfl h.region

theorem FarCandidate.weight (h : FarCandidate P K c z x b) : z ≤ 10^114 := by
  have hh := (remote_cutoff h.region).le.trans compact_last
  linarith only [h.activity,pow_le_pow_left₀ (Nat.cast_nonneg K) hh 2]

end Patterns.Weighted.AxisFlow
