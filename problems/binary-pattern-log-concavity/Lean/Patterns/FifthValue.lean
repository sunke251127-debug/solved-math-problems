import Patterns.FifthWinners

/-!
# The exact infimum of the fifth score

The function uses one sequence for all three splits. Its range
coincides with the values for the original positive centers, even
at weights where the infimum is not attained.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Filter Topology Axis Low Family

variable {Z : ℝ} (w : Family Z) {i : ℕ} {t z : ℝ}

def value (z : ℝ) := sInf (range (G z))

theorem range_eq (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2) :
    range (G w.z) = tail w 0 := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨hi,h⟩ := literal w hb hs hp x
    exact ⟨x+12,by omega,hi,h.symm⟩
  rintro ⟨n,_,hi,rfl⟩
  exact ⟨n-12,(all_lengths w hb hs hp n hi).symm⟩

theorem least (hz : z ∈ band i) : IsLeast (range (G z)) (G z (i+12)) := by
  refine ⟨mem_range_self _,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (minimum hz x).1

theorem value_band (hz : z ∈ band i) : value z = G z (i+12) :=
  (least hz).isGLB.csInf_eq (range_nonempty _)

theorem value_small (ht : 0 < t) (he : septic t = 0) (hz : 0 ≤ z) (hle : z ≤ t) :
    value z = Low.oddGap 5 (z/2^2) := by
  let u := shortest 2 (by decide) z hz
  have hg := ((tail_iff u rfl rfl rfl ht he 0).mpr hle).1
  rw [← range_eq u rfl rfl rfl] at hg
  exact hg.csInf_eq (range_nonempty _)

theorem value_glb (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2) :
    IsGLB (tail w 0) (value w.z) := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  rcases le_or_gt w.z t with h|h
  · rw [value_small ht he w.hz h]
    exact ((tail_iff w hb hs hp ht he 0).mpr h).1
  obtain ⟨i,hi,_⟩ := (partition ht he).mpr h
  rw [← range_eq w hb hs hp,value_band hi]
  exact (least hi).isGLB

theorem value_le (hz : 0 ≤ z) (x : ℕ) : value z ≤ G z x := by
  let u := shortest 2 (by decide) z hz
  have hg := value_glb u rfl rfl rfl
  rw [← range_eq u rfl rfl rfl] at hg
  exact hg.1 (mem_range_self x)

theorem below_limit (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    value z < Low.oddGap 5 (z/2^2) := by
  obtain ⟨x,hx⟩ := (past_root ht he hz).exists
  exact (value_le (ht.trans hz).le x).trans_lt hx

theorem value_switch (i : ℕ) :
    value (switch i) = G (switch i) (i+12) ∧
    value (switch i) = G (switch i) (i+13) := by
  have hv := value_band (at_switch i)
  exact ⟨hv,hv.trans (((adjacent (switch_spec i).1 i).2.1).mpr rfl)⟩

end Patterns.Weighted.Fifth.Steps
