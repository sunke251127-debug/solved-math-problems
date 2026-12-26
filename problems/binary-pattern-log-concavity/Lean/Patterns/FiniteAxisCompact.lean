import Patterns.FiniteAxisPairs

/-!
# A compact interval with no valid weight is eventually covered

If a compact set in the nonnegative axis misses validity, each
point has a neighborhood excluded by a finite word. Finitely many
such words suffice. The intervals used below have endpoints drawn
from a fixed finite set, so one length bound works for all of them.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter Topology

variable {P K M N : ℕ} {S : Set ℝ} {a b U : ℝ} {f : ℝ → ℚ}

theorem cover (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : IsCompact S)
    (hn : S ⊆ Ici 0) (he : ∀ z ∈ S, z ∉ valid P K) :
    ∃ N, ∀ z ∈ S, boundedFailure P K N z := by
  let A (n : ℕ) := {z | boundedFailure P K n z}
  have hm : Monotone A := fun _ _ hl _ h => extend_failure hl h
  have hc : S ⊆ ⋃ n, interior (A n) := by
    intro z hz
    obtain ⟨c,hc,h⟩ := witness_open hp hk (hn hz) (he z hz)
    refine mem_iUnion.mpr ⟨c.n,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact h.mono fun _ hx => ⟨c,le_rfl,hc,hx⟩
  have hd : Directed (· ⊆ ·) (fun n => interior (A n)) :=
    fun m n => ⟨max m n,interior_mono (hm (le_max_left _ _)),
      interior_mono (hm (le_max_right _ _))⟩
  obtain ⟨N,hN⟩ := hs.elim_directed_cover _ (fun _ => isOpen_interior) hc hd
  exact ⟨N,fun z hz => (show z ∈ A N from interior_subset (hN hz))⟩

theorem survives (hp : 1 ≤ P) (hk : 1 ≤ K) (ha : 0 ≤ a) (b : ℝ) :
    ∀ᶠ N in atTop, ∀ x ∈ Icc a b, ¬boundedFailure P K N x →
      ∃ y ∈ Icc a b, y ∈ valid P K := by
  by_cases h : ∃ y ∈ Icc a b, y ∈ valid P K
  · exact Eventually.of_forall fun _ _ _ _ => h
  push Not at h
  obtain ⟨M,hM⟩ := cover hp hk isCompact_Icc (fun _ hx => ha.trans hx.1) h
  filter_upwards [eventually_ge_atTop M] with N hN x hx hh
  exact (hh (extend_failure hN (hM x hx))).elim

theorem negative_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (M : ℕ) (f : ℝ → ℚ) :
    (negative P K M f).Finite :=
  ((cuts_finite hp hk M).subset (show {t ∈ cuts P K M | boundedFailure P K M (f t)} ⊆
    cuts P K M from fun _ h => h.1)).image _

theorem positive_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) (U : ℝ) :
    (positive P K N U).Finite :=
  (cuts_finite hp hk N).subset fun _ h => h.1

theorem negative_mem (hf : ∀ t ∈ cuts P K M, Probe P K M t (f t))
    (ha : a ∈ negative P K M f) : 0 ≤ a ∧ boundedFailure P K M a := by
  obtain ⟨t,⟨ht,he⟩,rfl⟩ := ha
  exact ⟨(hf t ht).1.le,he⟩

theorem certified_pair (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hf : ∀ t ∈ cuts P K M, Probe P K M t (f t))
    (hs : AtMostTwo (valid P K)) (ha : a ∈ negative P K M f)
    (hb : b ∈ negative P K M f) (U : ℝ) :
    ∀ᶠ N in atTop, ∀ x ∈ positive P K N U, ∀ y ∈ positive P K N U,
      ¬(a < x ∧ x < b ∧ b < y) := by
  obtain ⟨ha',c,_,hc⟩ := negative_mem hf ha
  obtain ⟨hb',d,_,hd⟩ := negative_mem hf hb
  have h₁ := invalid hp hk hc
  have h₂ := invalid hp hk hd
  filter_upwards [survives hp hk ha' b,survives hp hk hb' U] with N h₃ h₄ x hx y hy
  rintro ⟨hax,hxb,hby⟩
  obtain ⟨u,⟨hau,hub⟩,hu⟩ := h₃ x ⟨hax.le,hxb.le⟩ hx.2.2
  obtain ⟨v,⟨hbv,_⟩,hv⟩ := h₄ y ⟨hby.le,hy.2.1⟩ hy.2.2
  exact hs.no_alternation ⟨a,u,b,v,ha',hau.lt_of_ne (by rintro rfl; contradiction),
    hub.lt_of_ne (by rintro rfl; contradiction),hbv.lt_of_ne (by rintro rfl; contradiction),
    h₁,hu,h₂,hv⟩

end Patterns.Weighted.FiniteAxis
