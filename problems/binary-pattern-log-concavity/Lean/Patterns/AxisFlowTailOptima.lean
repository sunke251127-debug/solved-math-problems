import Patterns.AxisFlowTailFamilies
import Patterns.LongPatternFull

/-!
# Finite candidates for the infimum in the low range

A strict comparison against the reference
also excludes optimizers above the ceiling.
This allows an unconditional application of
the bounded-width and finite-retention results.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint LocalAxis LongPattern Set

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem lowRange.rectangle (h : lowRange P K) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (ht : z ≤ t) (hJ : 10^40 ≤ J+1) :
    Rectangle P K (max J (bound J t)) z := by
  intro c hc hi he
  have hh : c.k ≤ J := le_of_not_gt fun hg =>
    he.not_gt (h.strict hk hc (hJ.trans hg) hz hi)
  exact .inl ⟨(below h.bounds.1 hk hz ht hc hh hi he).le.trans (le_max_right _ _),
    hh.trans (le_max_left _ _)⟩

theorem lowRange.full_on (h : lowRange P K) (hk : 1 ≤ K) (t : ℝ) :
    ∃ J N, ∀ z ∈ Icc 0 t, z ∈ cap P K → FullList P K J N z := by
  refine ⟨max (10^40-1) (bound (10^40-1) t),LongPattern.full_on h.bounds.1 hk ?_⟩
  exact fun _ hz => h.rectangle hk hz.1 hz.2 (by norm_num)

theorem lowRange.full_cap (h : lowRange P K) (hk : 1 ≤ K) (hj : P < firstOddAtLeast K) :
    ∃ J N, ∀ z ∈ cap P K, FullList P K J N z := by
  have hp := h.bounds.1
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr hj
  obtain ⟨J,N,hN⟩ := h.full_on hk t
  exact ⟨J,N,fun z hz => hN z (cap_eq hp hk ht he ▸ hz) hz⟩

end Patterns.Weighted.AxisFlow
