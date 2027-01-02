import Patterns.LocalCuts

/-!
# One rational sample to the left of a finite contact

The open cells need no additional polynomial cuts. Every tested
row that is positive once stays positive on the positive axis.
A change in strict comparison therefore forces an actual contact.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def Probe (P K N : ℕ) (t : ℝ) (q : ℚ) :=
  0 < (q:ℝ) ∧ (q:ℝ) < t ∧ ∀ x ∈ Ico (q:ℝ) t, x ∉ cuts P K N

variable {P K N : ℕ} {t x y : ℝ} {q : ℚ} {c : Center}

theorem probe_exists (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : t ∈ cuts P K N) :
    ∃ q, Probe P K N t q := by
  have hl := zero_lt_one.trans (cuts_algebraic hp hk ht).2
  have hs : (cuts P K N \ {t})ᶜ ∈ 𝓝[<] t := mem_nhdsWithin_of_mem_nhds
    ((cuts_finite hp hk N).diff.isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨a,ha,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn (max_lt hl ha)
  obtain ⟨hr,h'⟩ := max_lt_iff.mp h₁
  exact ⟨r,hr,h₂,fun _ hz hh => he ⟨h'.trans_le hz.1,hz.2⟩ ⟨hh,hz.2.ne⟩⟩

theorem probes (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) :
    ∃ f : ℝ → ℚ, ∀ t ∈ cuts P K N, Probe P K N t (f t) := by
  classical
  have h (t : ℝ) : ∃ q, t ∈ cuts P K N → Probe P K N t q := by
    by_cases ht : t ∈ cuts P K N
    · obtain ⟨q,hq⟩ := probe_exists hp hk ht
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  exact ⟨fun t => (h t).choose,fun t => (h t).choose_spec⟩

theorem Probe.propagate (h : Probe P K N t q) (hn : c.n ≤ N)
    (hx : x ∈ Ico (q:ℝ) t) (hy : y ∈ Ico (q:ℝ) t) (hf : fails P K c x) :
    fails P K c y := by
  have pos (z : ℝ) (hz : z ∈ Ico (q:ℝ) t) := h.1.trans_le hz.1
  have hi (z : ℝ) (hz : z ∈ Ico (q:ℝ) t) : 0 < c.row z c.k :=
    (c.row_transfer c.k (pos _ hx).le (pos _ hz)).2 hf.2.1
  refine ⟨hf.1,hi _ hy,?_⟩
  by_contra! he
  obtain ⟨w,hw,hh⟩ := isPreconnected_Ico.intermediate_value₂ hx hy
    (f:=c.gap) (g:=reference P K)
    (fun z hz => (c.gap_continuousAt (hi z hz)).continuousWithinAt)
    (fun z hz => (reference_continuousAt P K (pos z hz).le).continuousWithinAt)
    hf.2.2.le he
  exact h.2.2 w hw ⟨(pos _ hw).le,c,hn,hf.1,hi w hw,hh⟩

theorem Probe.failure (h : Probe P K N t q) (hx : x ∈ Ico (q:ℝ) t) :
    boundedFailure P K N x ↔ boundedFailure P K N (q:ℝ) := by
  have hq : (q:ℝ) ∈ Ico (q:ℝ) t := ⟨le_rfl,h.2.1⟩
  exact ⟨fun ⟨c,hn,hc⟩ => ⟨c,hn,h.propagate hn hx hq hc⟩,
    fun ⟨c,hn,hc⟩ => ⟨c,hn,h.propagate hn hq hx hc⟩⟩

end Patterns.Weighted.LocalAxis
