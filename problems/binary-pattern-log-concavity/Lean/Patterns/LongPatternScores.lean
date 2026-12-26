import Patterns.AxisFailure

/-!
# The infimum restricted to a band of scores

Only the center score is restricted. The two terms in the reference
are already sharp once the first retained odd score is present.
One term uses pattern lengths tending to infinity at score K.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Family Set Filter Topology

def scores (P K J : ℕ) (z : ℝ) : Set ℝ :=
  {x | ∃ c : Center, c.fits P K ∧ c.k ≤ J ∧ 0 < c.row z c.k ∧ x = c.gap z}

def window (P K J : ℕ) : Set ℝ :=
  {z | 0 ≤ z ∧ IsGLB (scores P K J z) (reference P K z)}

variable {P K J : ℕ} {z η : ℝ}

theorem sharp (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (he : reference P K z < η) : ∃ x ∈ scores P K J z, x < η := by
  have h : ∃ (w : Family z) (k : ℕ), P ≤ w.a+w.b ∧ w.z = z ∧
      K ≤ k ∧ k ≤ J ∧ column w.model (w.correction false) k < η := by
    rcases min_lt_iff.mp he with h|h
    · obtain ⟨i,hi⟩ := ((column_length_limit P hp z hz K hk).eventually_lt_const h).exists
      exact ⟨shortest (P+i) (by omega) z hz,K,Nat.le_add_right _ _,rfl,le_rfl,
        (le_firstOddAtLeast K).trans hj,hi⟩
    let w := shortest P hp z hz
    exact ⟨w,firstOddAtLeast K,le_rfl,rfl,le_firstOddAtLeast _,hj,
      (limit_eq w rfl rfl (P:=P) rfl (z:=z) rfl (firstOddAtLeast_odd K)).trans_lt h⟩
  obtain ⟨w,k,hl,hw,hk',hj',hg⟩ := h
  obtain ⟨n,hn,hi,he'⟩ := ((eventually_ge_atTop 1).and ((w.supported_eventually k).and
    ((w.gap_tendsto false k (hk.trans hk')).eventually_lt_const hg))).exists
  let c := Center.ofFamily w n k hn (hk.trans hk')
  refine ⟨_,⟨c,⟨hl,hk'⟩,hj',?_,rfl⟩,?_⟩
  · rw [← hw]; exact hi
  rw [← hw]; exact he'

theorem window_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) :
    z ∈ window P K J ↔ ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      reference P K z ≤ c.gap z := by
  constructor
  · exact fun h c hc hi hb => h.2.1 ⟨c,hc,hi,hb,rfl⟩
  intro h
  refine ⟨hz,?_,?_⟩
  · rintro _ ⟨c,hc,hi,hb,rfl⟩
    exact h c hc hi hb
  intro b hb
  by_contra! hlt
  obtain ⟨x,hx,he⟩ := sharp hp hk hj hz hlt
  exact he.not_ge (hb hx)

theorem window_cap (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    window P K J ⊆ cap P K := by
  intro z hv
  refine ⟨hv.1,?_⟩
  by_contra! hc
  let w := shortest P hp z hv.1
  have h := negative_failure hp hv.1 hc w rfl rfl rfl rfl
  obtain ⟨n,hn,hi,hg⟩ := ((eventually_ge_atTop 1).and h).exists
  let c := Center.ofFamily w n (firstOddAtLeast K) hn (firstOddAtLeast_pos _ hk)
  exact hg.not_ge ((window_iff hp hk hj hv.1).mp hv c ⟨le_rfl,le_firstOddAtLeast K⟩ hj hi)

theorem valid_subset (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    valid P K ⊆ window P K J :=
  fun _ hv => (window_iff hp hk hj hv.1).mpr fun c hc _ =>
    (valid_iff hp hk hv.1).mp hv c hc

theorem valid_iff_windows (hp : 1 ≤ P) (hk : 1 ≤ K) :
    z ∈ valid P K ↔ ∀ J ≥ firstOddAtLeast K, z ∈ window P K J := by
  refine ⟨fun hv _ hj => valid_subset hp hk hj hv,?_⟩
  intro h
  have hz := (h _ le_rfl).1
  refine (valid_iff hp hk hz).mpr ?_
  intro c hc
  exact (window_iff hp hk (le_max_left _ c.k) hz).mp (h _ (le_max_left _ _))
    c hc (le_max_right _ _)

end Patterns.Weighted.LongPattern
