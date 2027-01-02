import Patterns.AxisFlowTailAllWidths

/-!
# Finite candidates for the infimum at every starting width

Intersect the bounded parameter interval with
the first-order cap before applying the strict
comparison. The finite retention theorem already
has this restricted domain.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint LocalAxis LongPattern Set

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem initialRange.rectangle (h : initialRange P K) (hk : 1 ≤ K)
    (hz : z ∈ cap P K) (ht : z ≤ t) (hJ : 10^160 ≤ J+1) :
    Rectangle P K (max J (bound J t)) z := by
  intro c hc hi he
  have hh : c.k ≤ J := le_of_not_gt fun hg =>
    he.not_gt (h.strict hk hc (hJ.trans hg) hz hi)
  exact .inl ⟨(below h.bounds.1 hk hz.1 ht hc hh hi he).le.trans (le_max_right _ _),
    hh.trans (le_max_left _ _)⟩

theorem initialRange.full_on (h : initialRange P K) (hk : 1 ≤ K) (t : ℝ) :
    ∃ J N, ∀ z ∈ Icc 0 t, z ∈ cap P K → FullList P K J N z := by
  let J := max (10^160-1) (bound (10^160-1) t)
  obtain ⟨N,hN⟩ := LongPattern.compact h.bounds.1 hk J (isCompact_Icc (a:=0) (b:=t))
  refine ⟨J,N,?_⟩
  intro z hz ht
  exact full_of_rectangle h.bounds.1 hk hz.1 (h.rectangle (J:=10^160-1) hk ht hz.2 (by norm_num))
    (hN z hz ht)

theorem initialRange.full_cap (h : initialRange P K) (hk : 1 ≤ K) (hj : P < firstOddAtLeast K) :
    ∃ J N, ∀ z ∈ cap P K, FullList P K J N z := by
  have hp := h.bounds.1
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr hj
  obtain ⟨J,N,hN⟩ := h.full_on hk t
  exact ⟨J,N,fun z hz => hN z (cap_eq hp hk ht he ▸ hz) hz⟩

end Patterns.Weighted.AxisFlow
