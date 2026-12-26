import Patterns.CriticalOrderCover
import Patterns.CriticalOrderFinite

/-!
# Where infinite switching can occur at bounded scores

On the left there is always a finite list, including at a valid root.
On the right only that root can require infinitely many formulas.
The strict comparison with the fixed early list is necessary and
sufficient, with no assumptions on derivatives or on high scores.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

variable {P K J : ℕ} {t : ℝ} {c : Center}

theorem cap_left (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) (hv : t ∈ cap P K) :
    ∀ᶠ z in 𝓝[<] t, z ∈ cap P K ∧ z ≤ t := by
  filter_upwards [Ioo_mem_nhdsLT ht] with z hz
  refine ⟨?_,hz.2.le⟩
  rcases le_or_gt (firstOddAtLeast K) P with hj|hj
  · rw [cap_unbounded hp hk hj]
    exact hz.1.le
  obtain ⟨w,⟨hw,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr hj
  rw [cap_eq hp hk hw he] at hv ⊢
  exact ⟨hz.1.le,hz.2.le.trans hv.2⟩

theorem band_left (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (ht : 0 < t) :
    OnFilter (scores P K J) (𝓝[<] t) := by
  by_cases hv : t ∈ LongPattern.window P K J
  · exact finite_on_cap hp hk hj (cap_left hp hk ht (window_cap hp hk hj hv))
  exact failing_formulas hp hk hj ht hv nhdsWithin_le_nhds

theorem right_location (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 ≤ t) (hi : ¬Formulas (scores P K J) t) :
    0 < t ∧ t ∈ LongPattern.window P K J ∧ firstCoeff P (firstOddAtLeast K) t = 0 := by
  have hv : t ∈ LongPattern.window P K J := by
    by_contra hx
    have ht' := ht.lt_of_ne fun he =>
      hx (LongPattern.valid_subset hp hk hj (unit_valid hp hk ⟨ht,he ▸ zero_le_one⟩))
    exact hi (failing_formulas hp hk hj ht' hx nhdsWithin_le_nhds)
  have hc := window_cap hp hk hj hv
  rcases le_or_gt (firstOddAtLeast K) P with ho|ho
  · apply False.elim
    apply hi
    apply finite_on_cap hp hk hj (U:=t+1)
    rw [cap_unbounded hp hk ho]
    filter_upwards [within one_pos t] with z hz
    exact ⟨ht.trans hz.1.le,hz.2⟩
  obtain ⟨w,⟨hw,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr ho
  rw [cap_eq hp hk hw he] at hc
  rcases hc.2.eq_or_lt with h|h
  · subst w
    exact ⟨hw,hv,he⟩
  apply False.elim
  apply hi
  apply finite_on_cap hp hk hj (U:=w)
  rw [cap_eq hp hk hw he]
  filter_upwards [Ioo_mem_nhdsGT h] with z hz
  exact ⟨⟨ht.trans hz.1.le,hz.2.le⟩,hz.2.le⟩

theorem band_switching_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 ≤ t) (hc : Target P K c) :
    ¬Formulas (scores P K J) t ↔
      t ∈ LongPattern.window P K J ∧ ∃ h : Switches P K c t, ∃ᶠ z in 𝓝[>] t, h.Beats J z := by
  constructor
  · intro hi
    obtain ⟨ht',hv,hr⟩ := right_location hp hk hj ht hi
    have hp' : LocalAxis.ColumnPass P K c t := by
      intro n hn hs
      exact (window_iff hp hk hj ht).mp hv (resize c n hn) hc.fits (hc.score.trans_le hj) hs
    obtain ⟨h⟩ := switches hp hk hc ht' hr hp'
    exact ⟨hv,h,(h.infinite_iff hk hj hv).mp hi⟩
  rintro ⟨hv,h,he⟩
  exact (h.infinite_iff hk hj hv).mpr he

end Patterns.Weighted.CriticalOrder
