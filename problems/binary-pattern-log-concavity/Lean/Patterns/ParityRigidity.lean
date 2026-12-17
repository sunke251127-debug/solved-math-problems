import Patterns.ParityCompact

/-! Exact characterization of every minimizing sequence. The score
must stabilize. Lengths may exchange places when the statistics agree. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

variable {l : Filter ℕ} {n m k : ℕ → ℕ} {u v : Bool} {K : ℕ}

private theorem escape (hK : 1 ≤ K) (hn : ∀ᶠ i in l, 1 ≤ n i) (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hc : ∀ᶠ i in l, 0 < pairs u v (n i) (m i) K)
    (hg : Tendsto (fun i => gap u v (n i) (m i) K) l (𝓝 (bound u v K))) :
    Tendsto (fun i => n i + m i) l atTop := by
  apply tendsto_atTop.mpr
  intro b
  have he : ∀ᶠ i in l, ∀ N ∈ range b, ∀ M ∈ range b,
      bound u v K ≠ gap u v N M K → gap u v (n i) (m i) K ≠ gap u v N M K := by
    apply (eventually_all_finset _).mpr
    intro N _
    apply (eventually_all_finset _).mpr
    intro M _
    by_cases h : bound u v K=gap u v N M K
    · exact Eventually.of_forall fun _ hh => (hh h).elim
    filter_upwards [hg.eventually_ne h] with i hi using fun _ => hi
  filter_upwards [he,hn,hm,hc] with i h hi hj hk
  by_contra hh
  exact h (n i) (mem_range.mpr (by omega)) (m i) (mem_range.mpr (by omega))
    (cutoff_strict hi hj hK le_rfl hk).ne rfl

theorem minimizing_iff (hK : 1 ≤ K)
    (hn : ∀ᶠ i in l, 1 ≤ n i) (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hk : ∀ᶠ i in l, K ≤ k i) (hc : ∀ᶠ i in l, 0 < pairs u v (n i) (m i) (k i)) :
    Tendsto (fun i => gap u v (n i) (m i) (k i)) l (𝓝 (bound u v K)) ↔
    (∀ᶠ i in l, k i=K) ∧ Tendsto (fun i => n i + m i) l atTop ∧
      Tendsto (fun i => direction u v (n i) (m i)) l (𝓝 (target u v K)) := by
  have he (h : ∀ᶠ i in l, k i=K) : (fun i => gap u v (n i) (m i) (k i)) =ᶠ[l]
      (fun i => gap u v (n i) (m i) K) := by
    filter_upwards [h] with i hi
    rw [hi]
  constructor
  · intro hg
    have ht : ∀ᶠ i in l, k i=K := by
      filter_upwards [hn,hm,hk,hc,hg.eventually_lt_const (bound_increasing u v hK
        (Nat.lt_succ_self K))] with i hi hj hu hv hl
      by_contra hh
      exact (cutoff_strict hi hj (show 1 ≤ K+1 by omega) (by omega) hv).not_ge hl.le
    have hs := hg.congr' (he ht)
    have hd : ∀ᶠ i in l, 0 < pairs u v (n i) (m i) K := by
      filter_upwards [ht,hc] with i hi hj
      rwa [← hi]
    have hb := escape hK hn hm hd hs
    exact ⟨ht,hb,(lengths_iff u v hK hn hm hb).mp hs⟩
  · rintro ⟨ht,hb,hl⟩
    exact ((lengths_iff u v hK hn hm hb).mpr hl).congr' (he ht).symm

end Patterns.Parity
