import Patterns.LocalChecks

/-!
# One finite table of centers on every compact set of weights

The bound is uniform and includes the critical point if present.
When the cap is bounded, the very same table works on the whole
axis in conjunction with the sign of the first correction.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

variable {P K N : ℕ} {S : Set ℝ} {t : ℝ}

def Table (P K N : ℕ) (S : Set ℝ) :=
  ∀ z ∈ S, z ∈ valid P K ↔ z ∈ cap P K ∧ ¬boundedFailure P K N z

theorem Table.finite (h : Table P K N S) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ∀ z ∈ S, z ∈ valid P K ↔ z ∈ cap P K ∧ ∀ c ∈ box P K N, ¬fails P K c z := by
  intro z hz
  rw [h z hz]
  apply and_congr_right
  intro _
  constructor
  · exact fun hn c hc hf => hn ⟨c,hc.2.1,hf⟩
  rintro hs ⟨c,hn,hf⟩
  exact hs c (bounded_test _ hp hk hf.1 hn hf.2.1 hf.2.2.le) hf

theorem DetectsBoth.compact (h : DetectsBoth P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : IsCompact S) : ∃ N, Table P K N S := by
  let A (n : ℕ) := {z | Checks P K n z}
  have hm : Monotone A := fun _ _ hl _ hz => Checks.mono hz hl
  have hc : S ⊆ ⋃ n, interior (A n) := by
    intro x _
    obtain ⟨n,hn⟩ := h.near hp hk x
    exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr hn⟩
  have hd : Directed (· ⊆ ·) (fun n => interior (A n)) :=
    fun m n => ⟨max m n,interior_mono (hm (le_max_left _ _)),
      interior_mono (hm (le_max_right _ _))⟩
  obtain ⟨n,hn⟩ := hs.elim_directed_cover _ (fun _ => isOpen_interior) hc hd
  exact ⟨n,fun _ hz => (checks_iff hp hk).mp (interior_subset (hn hz))⟩

theorem compact_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    DetectsBoth P K ↔ ∀ S : Set ℝ, IsCompact S → ∃ N, Table P K N S := by
  refine ⟨fun h _ hs => h.compact hp hk hs,?_⟩
  intro h
  apply detects_of_near hp hk
  intro t _
  obtain ⟨N,hN⟩ := h (Icc (t-1) (t+1)) isCompact_Icc
  refine ⟨N,?_⟩
  filter_upwards [Icc_mem_nhds (sub_lt_self t one_pos) (lt_add_of_pos_right t one_pos)]
    with z hz
  exact (checks_iff hp hk).mpr (hN _ hz)

theorem DetectsBoth.global (h : DetectsBoth P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : P < firstOddAtLeast K) : ∃ N, Table P K N univ := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr hj
  have hs : IsCompact (cap P K) := by rw [cap_eq hp hk ht he]; exact isCompact_Icc
  obtain ⟨N,hN⟩ := h.compact hp hk hs
  refine ⟨N,fun z _ => (checks_iff hp hk).mp ?_⟩
  intro hz
  exact (checks_iff hp hk).mpr (hN z hz) hz

theorem global_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : P < firstOddAtLeast K) :
    DetectsBoth P K ↔ ∃ N, Table P K N univ := by
  refine ⟨fun h => h.global hp hk hj,?_⟩
  rintro ⟨N,hn⟩
  exact (compact_iff hp hk).mpr fun _ _ => ⟨N,fun z _ => hn z (mem_univ z)⟩

end Patterns.Weighted.LocalAxis
