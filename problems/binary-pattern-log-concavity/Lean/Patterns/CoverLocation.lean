import Patterns.CoverCompact

/-!
# Every sufficiently long tie lies just to the right of the root

This is a uniform statement over all weights, with no convergence
assumption. We use a table on the closed cap and a separate tail
bound on every closed ray of failures. The neighborhood can be
empty if the root itself is already a failure.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern Turning CriticalOrder Set

variable {P K J : ℕ} {a t : ℝ}

def Unbounded (P K J : ℕ) :=
  ∀ N : ℕ, ∃ z : ℝ, 0 ≤ z ∧ ∃ c : Center, bandBest P K J c z ∧ N < c.n

theorem on_failures (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ha : 1 ≤ a) (hh : ∀ z ≥ a, z ∉ LongPattern.window P K J) :
    ∃ N, ∀ z ≥ a, ∀ c : Center, bandBest P K J c z → c.n ≤ N := by
  obtain ⟨N,hN⟩ := on_ray hp hk hj (b:=False) ha hh
  exact ⟨N,fun z hz c hc => (hN z hz c hc).resolve_right (fun h => h.1)⟩

theorem Unbounded.above (h : Unbounded P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) : P < firstOddAtLeast K := by
  by_contra! hh
  obtain ⟨N,hN⟩ := Ray.whole_axis hp hk hj hh
  obtain ⟨z,hz,_,hc,hn⟩ := h N
  exact hn.not_ge (length_of_table (hN z hz) hc)

theorem Unbounded.valid (h : Unbounded P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (ht : 0 < t)
    (hr : firstCoeff P (firstOddAtLeast K) t = 0) :
    t ∈ LongPattern.window P K J := by
  by_contra hv
  have hh := window_cap hp hk hj
  obtain ⟨M,hM⟩ := Ray.cap_table hp hk hj
  rw [cap_eq hp hk ht hr] at hh hM
  have he : ∀ z ≥ t, z ∉ LongPattern.window P K J := by
    intro z hz hu
    exact hv ((le_antisymm (hh hu).2 hz) ▸ hu)
  obtain ⟨N,hN⟩ := on_failures hp hk hj (root_ge_one hp hk ht hr) he
  obtain ⟨z,hz,c,hc,hn⟩ := h (max M N)
  rcases le_total z t with hu|hu
  · exact hn.not_ge ((length_of_table (hM z ⟨hz,hu⟩) hc).trans (le_max_left _ _))
  exact hn.not_ge ((hN z hu c hc).trans (le_max_right _ _))

theorem locate (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0) (ha : t < a) :
    ∃ N, ∀ z : ℝ, 0 ≤ z → ∀ c : Center, bandBest P K J c z → N < c.n →
      z ∈ Ioo t a ∧ Target P K c := by
  have hh := window_cap hp hk hj
  obtain ⟨M,hM⟩ := Ray.cap_table hp hk hj
  rw [cap_eq hp hk ht hr] at hh hM
  obtain ⟨N,hN⟩ := on_failures hp hk hj ((root_ge_one hp hk ht hr).trans ha.le)
    (fun _ hz hv => ha.not_ge (hz.trans (hh hv).2))
  obtain ⟨L,hL⟩ := one_column hp hk hj
  refine ⟨max (max M N) L,?_⟩
  intro z hz c hc hn
  have hm : max M N < c.n := (le_max_left _ _).trans_lt hn
  refine ⟨⟨lt_of_not_ge ?_,lt_of_not_ge ?_⟩,
    (hL z hz c hc).resolve_left ((le_max_right _ _).trans_lt hn).not_ge⟩
  · intro hu
    exact hm.not_ge ((length_of_table (hM z ⟨hz,hu⟩) hc).trans (le_max_left _ _))
  intro hu
  exact hm.not_ge ((hN z hu c hc).trans (le_max_right _ _))

end Patterns.Weighted.Cover
