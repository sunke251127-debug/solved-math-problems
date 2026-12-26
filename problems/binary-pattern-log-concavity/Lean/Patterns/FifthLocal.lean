import Patterns.FifthCorner

/-!
# Neighborhoods of a supercritical weight

Off the switches a single branch is valid locally. Exactly two
branches suffice near a switch. This identifies all points of
nondifferentiability above the root.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Filter Set Topology

variable {z t : ℝ} {i : ℕ}

theorem local_branch (hi : z ∈ band i) (hn : z ≠ switch i) :
    value =ᶠ[𝓝 z] (fun w => G w (i+12)) := by
  have hl := lt_mem_nhds (hi.1.lt_of_ne hn.symm)
  cases i with
  | zero =>
    filter_upwards [hl] with w hw
    exact value_band (by rw [band_zero]; exact hw.le : w ∈ band 0)
  | succ i =>
    filter_upwards [hl,gt_mem_nhds (hi.2 i (by omega))] with w hw hw'
    exact value_band (by rw [band_succ]; exact ⟨hw.le,hw'⟩ : w ∈ band (i+1))

theorem local_min (i : ℕ) :
    value =ᶠ[𝓝 (switch i)] (fun w => min (G w (i+12)) (G w (i+13))) := by
  have hu : ∀ᶠ w in 𝓝 (switch i), ∀ j, j < i → w < switch j := by
    cases i with
    | zero => exact Eventually.of_forall fun _ j hj => by omega
    | succ i =>
      filter_upwards [gt_mem_nhds (switch_anti (Nat.lt_succ_self i))] with w hw
      exact fun j hj => hw.trans_le (switch_anti.antitone (Nat.le_of_lt_succ hj))
  filter_upwards [hu,lt_mem_nhds (switch_anti (Nat.lt_succ_self i))] with w hw hl
  have hp := ((switch_spec (i+1)).1.trans hl).le
  refine le_antisymm (le_min (value_le hp _) (value_le hp _)) ?_
  rcases le_or_gt (switch i) w with h|h
  · rw [value_band (show w ∈ band i from ⟨h,hw⟩)]
    exact min_le_left _ _
  · have hs : w ∈ band (i+1) := by rw [band_succ]; exact ⟨hl.le,h⟩
    rw [value_band hs]
    exact min_le_right _ _

theorem value_continuous (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    ContinuousAt value z := by
  have h₀ := (ht.trans hz).le
  obtain ⟨i,hi,_⟩ := (partition ht he).mpr hz
  by_cases h : z = switch i
  · subst z
    have hc : ContinuousAt (fun w => min (G w (i+12)) (G w (i+13))) (switch i) :=
      (G_diff h₀ (i+12)).continuousAt.min (G_diff h₀ (i+13)).continuousAt
    exact hc.congr (local_min i).symm
  exact (G_diff h₀ (i+12)).continuousAt.congr (local_branch hi h).symm

theorem value_diff_iff (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    DifferentiableAt ℝ value z ↔ ∀ i, z ≠ switch i := by
  constructor
  · rintro hd i rfl
    exact corner i hd
  intro h
  obtain ⟨i,hi,_⟩ := (partition ht he).mpr hz
  exact (G_diff (ht.trans hz).le (i+12)).congr_of_eventuallyEq (local_branch hi (h i))

end Patterns.Weighted.Fifth.Steps
