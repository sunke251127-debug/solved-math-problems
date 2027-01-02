import Patterns.LongPatternWindow
import Patterns.LocalCount

/-!
# Bounded scores cannot accumulate distinct active contact weights

At each such weight one short representative is enough to record
the equality, even if a column had infinitely many ties. The bound
on the number of weights uses the split-independent list.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Set Filter Topology

def ties (P K J : ℕ) :=
  {z | z ∈ valid P K ∧ ∃ c : Center, c.k ≤ J ∧ contact P K c z}

variable {P K J N : ℕ} {S : Set ℝ} {z : ℝ} {c : Center}

theorem Retains.contact (h : Retains P K J N z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hv : z ∈ valid P K) (hi : c.k ≤ J) (hc : Joint.contact P K c z) :
    ∃ d ∈ list P K J N, d.p = c.p ∧ d.k = c.k ∧ Joint.contact P K d z := by
  obtain ⟨d,hd,hp',hk',hb,hg⟩ := h.match_le hp hk hc.1 hi hc.2.1 hc.2.2.le
  have he := (valid_iff hp hk hv.1).mp hv d hd.1.1 hb
  exact ⟨d,hd,hp',hk',hd.1.1,hb,le_antisymm (hg.trans hc.2.2.le) he⟩

theorem Retains.cut (h : Retains P K J N z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : z ∈ ties P K J) : z ∈ cuts P K N := by
  obtain ⟨hv,c,hi,hc⟩ := hz
  obtain ⟨d,hd,_,_,he⟩ := h.contact hp hk hv hi hc
  exact ⟨hv.1,d,hd.1.2.1,he⟩

theorem ties_subset (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) (hs : IsCompact S) :
    ∃ N, ties P K J ∩ S ⊆ cuts P K N := by
  obtain ⟨N,hN⟩ := compact hp hk J hs
  exact ⟨N,fun z hz => (hN z hz.2 (valid_subset_cap hp hk hz.1.1)).cut hp hk hz.1⟩

theorem ties_compact (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) (hs : IsCompact S) :
    (ties P K J ∩ S).Finite := by
  obtain ⟨N,hN⟩ := ties_subset hp hk J hs
  exact (cuts_finite hp hk N).subset hN

theorem ties_global (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ)
    (hj : P < firstOddAtLeast K) : (ties P K J).Finite := by
  obtain ⟨N,hN⟩ := global hp hk J hj
  exact (cuts_finite hp hk N).subset fun z hz =>
    (hN z (valid_subset_cap hp hk hz.1)).cut hp hk hz

theorem ties_count (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : ∀ z ∈ S, z ∈ cap P K → Retains P K J N z) :
    (ties P K J ∩ S).ncard ≤ 24*N^3*(2*N+1) := by
  have hh : ties P K J ∩ S ⊆ cuts P K N :=
    fun z hz => (h z hz.2 (valid_subset_cap hp hk hz.1.1)).cut hp hk hz.1
  exact (ncard_le_ncard hh (cuts_finite hp hk N)).trans (cuts_count hp hk N)

theorem score_diverges (hp : 1 ≤ P) (hk : 1 ≤ K) {f : ℕ → ℝ} {g : ℕ → Center}
    (hf : Function.Injective f) (ht : Tendsto f atTop (𝓝 z))
    (hv : ∀ i, f i ∈ valid P K) (hg : ∀ i, contact P K (g i) (f i)) :
    Tendsto (fun i => (g i).k) atTop atTop := by
  refine tendsto_atTop.2 fun J => ?_
  have hs := ties_compact hp hk J (isCompact_Icc (a:=z-1) (b:=z+1))
  obtain ⟨M,hM⟩ := (hs.preimage hf.injOn).bddAbove
  have he : ∀ᶠ i in atTop, f i ∈ Icc (z-1) (z+1) :=
    ht (Icc_mem_nhds (sub_lt_self z one_pos) (lt_add_of_pos_right z one_pos))
  filter_upwards [eventually_gt_atTop M,he] with i hi hh
  exact le_of_not_gt fun h => hi.not_ge (hM (show i ∈ f ⁻¹' (ties P K J ∩ Icc (z-1) (z+1)) from ⟨⟨hv i,g i,h.le,hg i⟩,hh⟩))

end Patterns.Weighted.LongPattern
