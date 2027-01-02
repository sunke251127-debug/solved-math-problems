import Patterns.FiniteAxisGenuine

/-!
# The eventual mark count is exact

For fixed M and U, a single large N recovers the true number of
returns tagged by failures of length at most M. This includes
singletons and does not require the two-interval theorem.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter

variable {P K M N : ℕ} {U : ℝ} {f : ℝ → ℚ}

theorem probe_intervals (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hf : ∀ t ∈ cuts P K M, Probe P K M t (f t)) (U : ℝ) :
    ∀ᶠ N in atTop, ∀ a ∈ negative P K M f, ∀ b ∈ insert U (negative P K M f),
      ∀ x ∈ Icc a b, ¬boundedFailure P K N x → ∃ y ∈ Icc a b, y ∈ valid P K := by
  have hA := negative_finite hp hk M f
  exact (eventually_all_finite hA).mpr fun _ ha =>
    (eventually_all_finite (hA.insert U)).mpr fun b _ =>
      survives hp hk (negative_mem hf ha).1 b

theorem match_marks (hp : 1 ≤ P) (hk : 1 ≤ K) (M : ℕ) (U : ℝ) :
    ∀ᶠ N in atTop, ∃ g : ℝ → ℝ,
      MapsTo g (marks P K M N U) (genuine P K M U) ∧
      StrictMonoOn g (marks P K M N U) ∧ ∀ t ∈ marks P K M N U, t ≤ g t := by
  classical
  obtain ⟨f,hf⟩ := probes hp hk M
  filter_upwards [eventually_ge_atTop M,probe_intervals hp hk hf U] with N hl h
  have pick : ∀ t ∈ marks P K M N U, ∃ a ∈ negative P K M f,
      IsLeast (positive P K N U ∩ Ioi a) t := by
    rw [marks_eq hp hk hl hf]
    exact fun _ ht => ht.2
  choose! a ha using pick
  have lift : ∀ t ∈ marks P K M N U, ∃ u ∈ genuine P K M U,
      IsLeast (valid P K ∩ Ici (a t)) u ∧ a t < u := by
    intro t ht
    obtain ⟨hn,hw⟩ := negative_mem hf (ha t ht).1
    have hat : a t < t := (ha t ht).2.1.2
    exact genuine_least hp hk hn hw (h (a t) (ha t ht).1 U (mem_insert _ _)
      t ⟨hat.le,ht.1⟩ ht.2.1)
  choose! g hg using lift
  refine ⟨g,fun t ht => (hg t ht).1,?_,?_⟩
  · intro t ht u hu htu
    have hta : t ≤ a u := le_of_not_gt fun h' =>
      htu.not_ge ((ha u hu).2.2 ⟨(ha t ht).2.1.1,h'⟩)
    have hat : a t < t := (ha t ht).2.1.2
    obtain ⟨v,hv,he⟩ := h (a t) (ha t ht).1 (a u) (mem_insert_of_mem _ (ha u hu).1)
      t ⟨hat.le,hta⟩ ht.2.1
    exact (((hg t ht).2.1.2 ⟨he,hv.1⟩).trans hv.2).trans_lt (hg u hu).2.2
  intro t ht
  obtain ⟨hn,hw⟩ := negative_mem hf (ha t ht).1
  obtain ⟨b,hb,hab,hbg,hs⟩ := last_success hp hk hn (hg t ht).2.2 (extend_failure hl hw)
    (passes hp hk (hg t ht).1.2.1 N)
  exact ((ha t ht).2.2 ⟨⟨hb,hbg.trans (hg t ht).1.1,hs⟩,hab⟩).trans hbg

theorem exact_count (hp : 1 ≤ P) (hk : 1 ≤ K) (M : ℕ) (U : ℝ) :
    ∀ᶠ N in atTop, (marks P K M N U).ncard = (genuine P K M U).ncard := by
  filter_upwards [eventually_ge_atTop M,match_marks hp hk M U] with N hl h
  obtain ⟨g,hm,hi,_⟩ := h
  have hh := genuine_finite_le hp hk hl U
  exact (ncard_le_ncard_of_injOn g hm hi.injOn hh.1).antisymm hh.2

end Patterns.Weighted.FiniteAxis
