import Patterns.FifthWeight
import Patterns.FifthValue
import Patterns.FifthExamples

/-!
# Which cutoffs can the fifth score obstruct through weight 35?

For cutoffs up to three the third limiting score is already
smaller. At cutoffs four and five the fifth limit is the active
reference above the septic root, so a finite fifth score wins.
All statements here concern this column alone.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Low Family Axis Switch

variable {z t : ℝ} {K : ℕ}

theorem value_anti : StrictAntiOn value (Ici 0) := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  intro z hz w hw h
  rcases le_or_gt z t with hzt|hzt
  · rw [value_small ht he hz hzt]
    have ho : oddGap 5 (w/2^2) < oddGap 5 (z/2^2) :=
      oddGap_strict (by decide) (div_nonneg hz (by norm_num))
        (div_lt_div_of_pos_right h (by norm_num))
    rcases le_or_gt w t with hwt|hwt
    · rwa [value_small ht he hw hwt]
    exact (below_limit ht he hwt).trans ho
  obtain ⟨i,hi,_⟩ := (partition ht he).mpr hzt
  rw [value_band hi]
  exact (value_le hw (i+12)).trans_lt (G_anti (by omega : 1 ≤ i+12) hz hw h)

theorem value_exact :
    value 35 =
      -13442540360813853185649139444894616898 / 4667813129178566746177674667493928121 := by
  have h : (35:ℝ) ∈ band (888+1) := by
    rw [band_succ]
    exact ⟨(around_35.2.2.trans (by norm_num)).le,(lt_trans (by norm_num) around_35.1.1)⟩
  rw [value_band h]
  norm_num [G,left,center,right]

theorem uniform_lower (hz : 0 ≤ z) (hle : z ≤ 35) : -3 < value z := by
  apply lt_of_lt_of_le _ (value_anti.antitoneOn hz (show (0:ℝ) ≤ 35 by norm_num) hle)
  rw [value_exact]
  norm_num

theorem reference_le (hk : 1 ≤ K) (hz : 0 ≤ z) {j : ℕ} (ho : j%2 = 1) (hj : K ≤ j) :
    reference 2 K z ≤ oddGap j (z/2^2) := by
  let w := shortest 2 (by decide) z hz
  have h := w.envelope_le_column 2 (by decide) z hz le_rfl le_rfl K j hk hj
  rw [reference_eq (by decide) hk hz]
  simpa only [shortest_odd_limit 2 (by decide) z hz j ho,Nat.cast_ofNat] using
    (show envelope 2 (by decide) z hz K ≤
      column (shortest 2 (by decide) z hz).model ((shortest 2 (by decide) z hz).correction false) j from h)

theorem low_cutoff (hk : 1 ≤ K) (hK : K ≤ 3) (hz : 34 < z) :
    reference 2 K z < -5 := by
  have hz' : 0 ≤ z := by linarith
  have h₃ : oddGap 3 ((34:ℝ)/2^2) < -5 := by
    norm_num [oddGap,loss,pol,Patterns.Weighted.scale]
  refine (reference_le hk hz' (j:=3) (by decide) hK).trans_lt (lt_trans ?_ h₃)
  exact oddGap_strict (by decide) (by norm_num) (div_lt_div_of_pos_right hz (by norm_num))

theorem active (ht : 0 < t) (he : septic t = 0) (hz : t < z) (hk : K = 4 ∨ K = 5) :
    reference 2 K z = oddGap 5 (z/2^2) := by
  have hz' := ht.trans hz
  have hs : 0 < septic z :=
    lt_of_not_ge fun h => hz.not_ge ((range_iff ht he hz'.le).mp h)
  have ho : firstOddAtLeast K = 5 := by rcases hk with rfl|rfl <;> decide
  have hc := ((positive_iff hz'.le).mp hs).le
  rw [← ho] at hc
  rw [reference_odd (by decide) hz'.le hc,ho,Nat.cast_ofNat]

theorem obstruction (ht : 0 < t) (he : septic t = 0) (hz : 0 ≤ z) (hle : z ≤ 35)
    (hk : 1 ≤ K) (hK : K ≤ 5) :
    (value z < reference 2 K z ↔ t < z ∧ (K = 4 ∨ K = 5)) := by
  rcases le_or_gt z t with h|h
  · rw [value_small ht he hz h]
    exact iff_of_false (reference_le hk hz (by decide) hK).not_gt (fun a => h.not_gt a.1)
  by_cases h' : K ≤ 3
  · have hw : 34 < z := by linarith only [(enclosure ht he).1,h]
    have hn := low_cutoff hk h' hw
    exact iff_of_false (by linarith only [hn,uniform_lower hz hle]) (by omega)
  have h₅ : K = 4 ∨ K = 5 := by omega
  rw [active ht he h h₅]
  exact iff_of_true (below_limit ht he h) ⟨h,h₅⟩

end Patterns.Weighted.Fifth.Steps
