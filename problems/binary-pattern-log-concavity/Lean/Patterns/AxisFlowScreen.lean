import Patterns.AxisFlowNoLong

/-!
# A necessary test independent of the actual center

Retain the first correction at every cutoff.
Only large starting widths together with high
cutoffs need a second test on the reference value.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisPressure

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

def Screen (P K : ℕ) (z : ℝ) : Prop :=
  z ∈ cap P K ∧ (55 ≤ P → 278 ≤ K →
    z/(P:ℝ)^2 < 506 ∨ (756 < z/(P:ℝ)^2 ∧ reference P K z < 944/1000 ∧
      (10^28 ≤ z/(P:ℝ)^2 → reference P K z < 1/5)))

theorem valid_screen (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : z ∈ valid P K) : Screen P K z := by
  refine ⟨valid_subset_cap hp hk hv,?_⟩
  intro hw hh
  rcases outside_strip hp ⟨hh,Or.inl hw⟩ hv with hl|hl
  · rw [max_eq_left hw] at hl
    exact .inl ((div_lt_iff₀ (by positivity)).mpr hl)
  refine .inr ⟨?_,low_value hp hv hl.le le_rfl,large_value hp hv le_rfl (by linarith [hv.1])⟩
  rw [max_eq_left hw] at hl
  exact (lt_div_iff₀ (by positivity)).mpr hl

theorem high_cutoff_of_long (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hz : 0 ≤ z) (hl : LongWord c)
    (hg : c.gap z ≤ reference P K z) : 278 ≤ K := by
  have ho := (long_contact hP hK hc hp hk hz hg hl).2.1
  have hr := (slot_range c).1
  have hm := firstOddAtLeast_le_of_odd (hc.2.trans hr) ho
  have he := (split_index hp (firstOddAtLeast_odd K) ho hm
    (sharp_index hP hK hc hp hk hl hz hg)).1
  have ht := odd_le_succ K
  omega

theorem long_screen (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : LongWord c)
    (h : Screen P K z) : reference P K z < c.gap z := by
  by_contra! hg
  have hh := high_cutoff_of_long hP hK hc hp hk h.1.1 hl hg
  obtain ⟨he,_,ht⟩ := long_contact hP hK hc hp hk h.1.1 hg hl
  rw [he] at ht
  rcases h.2 (by omega) hh with hu|⟨hu,hv,hw⟩
  · exact ht.not_ge hu.le
  exact hg.not_gt (long_back hp hh hP hc h.1.1 hl h.1.2 (by linarith) hv hw)

theorem long_valid (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : LongWord c)
    (h : z ∈ valid P K) : reference P K z < c.gap z :=
  long_screen hP hK hc hp hk hl (valid_screen hP hK h)

end Patterns.Weighted.AxisFlow
