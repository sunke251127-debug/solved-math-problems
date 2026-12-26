import Patterns.LocalProbe

/-!
# A two-interval test using only the table and one probe per cut

Test the cut itself, then a rational weight between the preceding
cut and this one. A successful return has no failure at the cut
but has a failure at the probe. No test to its right is imposed,
so a singleton at a cut or at the endpoint cannot be lost.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def marked (P K N : ℕ) (f : ℝ → ℚ) :=
  {t ∈ cuts P K N | t ∈ cap P K ∧ ¬boundedFailure P K N t ∧
    boundedFailure P K N (f t : ℝ)}

variable {P K N : ℕ} {t U : ℝ} {f : ℝ → ℚ}

theorem marked_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) (f : ℝ → ℚ) :
    (marked P K N f).Finite := (cuts_finite hp hk N).subset fun _ ht => ht.1

theorem Table.probe_iff (h : Table P K N (Icc 0 U)) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hf : ∀ t ∈ cuts P K N, Probe P K N t (f t)) (ht : t ≤ U) :
    t ∈ returns (valid P K) ↔ t ∈ marked P K N f := by
  constructor
  · intro hr
    have hc := h.return_mem hp hk hr ht
    obtain ⟨ha,hb⟩ := (h t ⟨hr.1.1,ht⟩).mp hr.1
    obtain ⟨c,hm,_,he⟩ := h.return_crossing hp hk hr ht
    have hh : ∀ᶠ z in 𝓝[<] t, fails P K c z := he
    obtain ⟨z,hz,hy⟩ := (hh.and (Ioo_mem_nhdsLT (hf t hc).2.1)).exists
    exact ⟨hc,ha,hb,((hf t hc).failure (x:=z) ⟨hy.1.le,hy.2⟩).mp ⟨c,hm.2.1,hz⟩⟩
  rintro ⟨hc,ha,hb,he⟩
  have hh := hf t hc
  refine ⟨(h t ⟨hc.1,ht⟩).mpr ⟨ha,hb⟩,_,hh.1.le,hh.2.1,?_⟩
  intro z hz
  obtain ⟨_,_,hg⟩ := (hh.failure (x:=z) ⟨hz.1.le,hz.2⟩).mpr he
  exact invalid hp hk hg

theorem Table.test (h : Table P K N (Icc 0 U)) (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : 1 ≤ U)
    (hf : ∀ t ∈ cuts P K N, Probe P K N t (f t)) :
    AtMostTwo (valid P K ∩ Icc 0 U) ↔ (marked P K N f ∩ Icc 0 U).ncard ≤ 1 := by
  have he : returns (valid P K ∩ Icc 0 U) = marked P K N f ∩ Icc 0 U := by
    rw [clipped_returns]
    ext t
    exact and_congr_left fun ht => h.probe_iff hp hk hf ht.2
  rw [returns_iff ((valid_closed hp hk).inter isClosed_Icc) (fun _ hv => hv.1.1)
    (fun _ hz => ⟨unit_valid hp hk hz,hz.1,hz.2.trans hu⟩),he]
  haveI : Finite ↥(marked P K N f ∩ Icc 0 U) := ((marked_finite hp hk N f).inter_of_left _).to_subtype
  exact ncard_le_one_iff_subsingleton.symm

theorem Table.full_test (h : Table P K N univ) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hf : ∀ t ∈ cuts P K N, Probe P K N t (f t)) :
    AtMostTwo (valid P K) ↔ (marked P K N f).ncard ≤ 1 := by
  have he : returns (valid P K) = marked P K N f := by
    ext t
    have hh : Table P K N (Icc 0 t) := fun z _ => h z (mem_univ z)
    exact hh.probe_iff hp hk hf le_rfl
  rw [returns_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk),he]
  haveI : Finite ↥(marked P K N f) := (marked_finite hp hk N f).to_subtype
  exact ncard_le_one_iff_subsingleton.symm

end Patterns.Weighted.LocalAxis
