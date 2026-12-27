import Patterns.RatioTable
import Patterns.JointLocal

/-!
# Every center reaching the reference, including at invalid weights

At any bounded score cutoff, strictness of the first correction
gives a uniform length bound on compact weight sets. At large
weights use the explicit bound for the non-full rows.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Axis Joint LastShift Set Filter Topology

variable {P K J : ℕ} {c : Center} {z : ℝ}

def weak (P K J : ℕ) : Set Center :=
  {c | c.fits P K ∧ c.k ≤ J ∧ ∃ z : ℝ, 0 ≤ z ∧ 0 < c.row z c.k ∧ c.gap z ≤ reference P K z}

def violations (P K J : ℕ) : Set Center :=
  {c | c.k ≤ J ∧ ∃ z : ℝ, 0 ≤ z ∧ fails P K c z}

def pairs (P K J : ℕ) : Set (ℝ × Center) :=
  {x | 0 ≤ x.1 ∧ x.2.k ≤ J ∧ contact P K x.2 x.1}

theorem compact_strict (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) (U : ℝ)
    (h : ∀ z ∈ Icc 1 U, 0 < firstCoeff P (firstOddAtLeast K) z) :
    ∃ N, ∀ z ∈ Icc 1 U, ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      c.gap z ≤ reference P K z → c.n ≤ N := by
  let B := Uniform.bound P K J
  let S := columns P K J B
  let A (n : ℕ) := {z | ∀ m ≥ n, ∀ c ∈ S, reference P K z < trial c z m}
  have hm : Monotone A := fun _ _ hl _ hz _ hi => hz _ (hl.trans hi)
  have he : Icc 1 U ⊆ ⋃ n, interior (A n) := by
    intro t ht
    obtain ⟨n,hn⟩ := uniform_strict hp hk ht.1 (h t ht) (column_count P K J B).1
      (fun _ hc => hc.1)
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact hn.mono fun _ hx m hl c hc => (hx m hl c hc).2
  have hd : Directed (· ⊆ ·) (fun n => interior (A n)) :=
    fun m n => ⟨max m n,interior_mono (hm (le_max_left _ _)),
      interior_mono (hm (le_max_right _ _))⟩
  obtain ⟨N,hN⟩ := isCompact_Icc.elim_directed_cover _ (fun _ => isOpen_interior) he hd
  refine ⟨N,?_⟩
  intro z hz c hc hi hb hg
  have hu := Uniform.below hp hk (zero_le_one.trans hz.1) hc hi hb hg
  have ha : z ∈ A N := interior_subset (hN hz)
  exact le_of_not_gt fun hl => hg.not_gt
    (ha c.n hl.le (resize c 1 le_rfl) ⟨hc,hi,hu,rfl⟩)

theorem all_weights (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    (weak P K J).Finite := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (table hp hk hj J)
  obtain ⟨N,hN⟩ := compact_strict hp hk J U
    (fun _ hz => coeff_pos_of_le hp (firstOddAtLeast_pos K hk) hj (zero_le_one.trans hz.1))
  apply ((box_finite P K N).union (finite P K J)).subset
  rintro c ⟨hc,hi,z,hz,hb,hg⟩
  have hl : 1 < z := lt_of_not_ge fun h => hg.not_gt (unit_strict hp hk ⟨hz,h⟩ c hc hb)
  rcases le_total z U with h|h
  · exact .inl (bounded_test c hp hk hc (hN z ⟨hl.le,h⟩ c hc hi hb hg) hb hg)
  exact .inr (hU z h c hc hi hb hg)

theorem pair_bound (hp : 1 ≤ P) (hk : 1 ≤ K) (hf : (weak P K J).Finite) :
    (pairs P K J).Finite := by
  have ha := hf.biUnion (fun c _ => contact_finite hp hk c)
  apply (ha.prod hf).subset
  rintro ⟨z,c⟩ ⟨hz,hi,hc⟩
  have he : c ∈ weak P K J := ⟨hc.1,hi,z,hz,hc.2.1,hc.2.2.le⟩
  exact ⟨mem_biUnion he ⟨hz,hc⟩,he⟩

end Patterns.Weighted.Ratio
