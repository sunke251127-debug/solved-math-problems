import Patterns.LocalCompact
import Patterns.JointRoot

/-!
# Algebraic subdivisions of the full validity test

The cap and a bounded failure test have finite algebraic subdivisions.
Thus a length table on the full axis gives the same property for
validity, with the truth value at every cut retained individually.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set

variable {P K N : ℕ} {t : ℝ}

theorem upper_pieces (ht : IsAlgebraic ℚ t) : Pieces (fun z => z ≤ t) := by
  refine ⟨{t},finite_singleton _,by simpa using ht,?_⟩
  intro I hi _ he x hx y hy
  have hh (u) (hu : u ∈ I) (v) (hv : v ∈ I) (hl : u ≤ t) : v ≤ t := by
    by_contra! h
    exact he t (hi.ordConnected.out hu hv ⟨hl,h.le⟩) (mem_singleton t)
  exact ⟨hh x hx y hy,hh y hy x hx⟩

theorem cap_pieces (hp : 1 ≤ P) (hk : 1 ≤ K) : Pieces (fun z => z ∈ cap P K) := by
  rcases le_or_gt (firstOddAtLeast K) P with h|h
  · rw [cap_unbounded hp hk h]
    exact (Pieces.const True).congr fun _ hz => iff_of_true trivial hz.le
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr h
  rw [cap_eq hp hk ht he]
  exact (upper_pieces (algebraic hp (firstOddAtLeast_odd K) ht he)).congr
    fun _ hz => (and_iff_right hz.le).symm

theorem Table.pieces (h : Table P K N univ) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Pieces (fun z => z ∈ valid P K) :=
  ((cap_pieces hp hk).both (bounded_failure_pieces hp hk N).neg).congr
    fun z _ => (h z (mem_univ z)).symm

theorem DetectsBoth.pieces (h : DetectsBoth P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : P < firstOddAtLeast K) : Pieces (fun z => z ∈ valid P K) := by
  obtain ⟨_,hn⟩ := h.global hp hk hj
  exact hn.pieces hp hk

theorem DetectsBoth.pieces_up_to (h : DetectsBoth P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : IsAlgebraic ℚ t) : Pieces (fun z => z ∈ valid P K ∧ z ≤ t) := by
  obtain ⟨N,hN⟩ := h.compact hp hk (isCompact_Icc (a:=0) (b:=t))
  apply (((cap_pieces hp hk).both (bounded_failure_pieces hp hk N).neg).both
    (upper_pieces ht)).congr
  intro z hz
  by_cases hl : z ≤ t
  · rw [hN z ⟨hz.le,hl⟩]
  simp only [hl,and_false]

end Patterns.Weighted.LocalAxis
