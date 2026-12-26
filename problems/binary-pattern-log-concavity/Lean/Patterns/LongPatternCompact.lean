import Patterns.LongPatternBound
import Patterns.LongPatternSelection

/-!
# Uniform selection at bounded scores

Inside the first-order cap a compact set of weights admits one
length bound for all pattern lengths, all orientations and all
scores K through J. No estimate on high scores is used.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Turning Set Filter Topology

def Retains (P K J N : ℕ) (z : ℝ) :=
  ∀ c : Center, c.fits P K → c.k ≤ J → Shortens P K c N z

variable {P K J N : ℕ} {S : Set ℝ} {c : Center} {z : ℝ}

theorem closed_cap (hp : 1 ≤ P) (hk : 1 ≤ K) : IsClosed (cap P K) := by
  rcases le_or_gt (firstOddAtLeast K) P with h|h
  · rw [cap_unbounded hp hk h]; exact isClosed_Ici
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr h
  rw [cap_eq hp hk ht he]
  exact isClosed_Icc

theorem column_compact (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : IsCompact S)
    (hc : c.fits P K) : ∃ N, ∀ z ∈ S, z ∈ cap P K → Shortens P K c N z := by
  let A (n : ℕ) := {z | z ∈ cap P K → Shortens P K c n z}
  have hm : Monotone A := fun _ _ hl _ hz ht => (hz ht).mono hl
  have he : S ∩ cap P K ⊆ ⋃ n, interior (A n) := by
    intro t ht
    obtain ⟨n,hn⟩ := near_column hp hk ht.2 hc
    exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr hn⟩
  have hd : Directed (· ⊆ ·) (fun n => interior (A n)) :=
    fun m n => ⟨max m n,interior_mono (hm (le_max_left _ _)),
      interior_mono (hm (le_max_right _ _))⟩
  obtain ⟨n,hn⟩ := (hs.inter_right (closed_cap hp hk)).elim_directed_cover _
    (fun _ => isOpen_interior) he hd
  exact ⟨n,fun _ hz ht => interior_subset (hn ⟨hz,ht⟩) ht⟩

theorem compact (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) (hs : IsCompact S) :
    ∃ N, ∀ z ∈ S, z ∈ cap P K → Retains P K J N z := by
  obtain ⟨U,hU⟩ := hs.bddAbove
  let B := max J (bound J U)
  let s := box P K (B+2)
  have h : ∀ c ∈ s, ∃ N, ∀ z ∈ S, z ∈ cap P K → Shortens P K c N z :=
    fun _ hc => column_compact hp hk hs hc.1
  choose! f hf using h
  obtain ⟨N,hN⟩ := ((box_finite P K (B+2)).image f).bddAbove
  refine ⟨N,?_⟩
  intro z hz ht c hc hi
  rcases lt_or_ge c.p (bound J U) with hl|hl
  · let d := resize c (B+2) (by omega)
    have hd : d ∈ s := in_box hc (hl.le.trans (le_max_right _ _)) (hi.trans (le_max_left _ _))
    exact (hf d hd z hz ht).mono (hN (mem_image_of_mem f hd))
  intro n hn hb he
  exact (he.not_gt (excluded (c:=resize c n (by omega)) hp hk ht.1 (hU hz) hc hi hl hb)).elim

theorem global (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) (hj : P < firstOddAtLeast K) :
    ∃ N, ∀ z ∈ cap P K, Retains P K J N z := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr hj
  have hs : IsCompact (cap P K) := by rw [cap_eq hp hk ht he]; exact isCompact_Icc
  obtain ⟨N,hN⟩ := compact hp hk J hs
  exact ⟨N,fun z hz => hN z hz hz⟩

end Patterns.Weighted.LongPattern
