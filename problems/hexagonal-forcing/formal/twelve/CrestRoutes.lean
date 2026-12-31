import CrestHarvest
import Crest5x0Ray
import Crest6x0Ray
import Crest5x5Ray
import Crest6x4Ray
import Crest6x5Ray
import Crest6x7Ray

/-! Realizations with no ternary terminals. Two of the eight progressions use the previous two-port seeds. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {q v n : ℕ}

theorem root5x2 (j : ℕ) : RealCensus (5+4*j) 0 0 2 := by
  obtain ⟨D,a,c⟩ := TrineW5x2.seed.iterate (by decide) (by rw [formula];decide +kernel) j
  have hk : 3≤5+4*j := by omega
  exact crest_panel hk a c TrineW5x2.central_region TrineW5x2.central_size
    TrineW5x2.central_contacts (by decide)

theorem root6x2 (j : ℕ) : RealCensus (6+4*j) 0 0 2 := by
  obtain ⟨D,a,c⟩ := TrineW6x2.seed.iterate (by decide) (by rw [formula];decide +kernel) j
  have hk : 3≤6+4*j := by omega
  exact crest_panel hk a c TrineW6x2.central_region TrineW6x2.central_size
    TrineW6x2.central_contacts (by decide)

theorem zero_root (hk : 3≤k) : RealCensus k 0 0 0 := by
  by_cases p : (k-3)%4≤1
  · obtain ⟨A,g,e,f,u⟩ := (graph_minimum (show 1≤k by omega)).1
    have a : Optimal A k := ⟨e,f,u,g⟩
    obtain ⟨M,y⟩ := f
    let D : World := ⟨A,M,flat_iff_holeFree.mpr e,y⟩
    exact ⟨D,a,empty_root (D:=D) hk a
      (D.no_defects hk (u ▸ D.firm (witness_iff D.A)) (D.clean_min u g).2.1 p)⟩
  obtain ⟨j,b⟩ : ∃ j, k=5+4*j ∨ k=6+4*j := ⟨(k-5)/4,by omega⟩
  rcases b with rfl|rfl
  · exact Crest5x0.extend j
  exact Crest6x0.extend j

theorem route (hk : 3≤k) (f : RootChoice k q) : RealCensus k 0 0 q := by
  rcases f with rfl|⟨x,y,z⟩|⟨x,y,z⟩
  · exact zero_root hk
  · obtain ⟨j,b⟩ : ∃ j, k=5+4*j ∨ k=6+4*j := ⟨(k-5)/4,by omega⟩
    rcases b with rfl|rfl <;> rcases z with rfl|rfl
    · exact root5x2 j
    · exact Crest5x5.extend j
    · exact root6x2 j
    exact Crest6x5.extend j
  obtain ⟨j,rfl⟩ : ∃ j, k=6+4*j := ⟨(k-6)/4,by omega⟩
  rcases z with rfl|rfl
  · exact Crest6x4.extend j
  exact Crest6x7.extend j

theorem census_exact (hk : 3≤k) : RealCensus k v n q ↔ CensusRule k v n q := by
  refine ⟨census_must hk,?_⟩
  unfold CensusRule
  split
  next h =>
    subst v
    rintro ⟨rfl,z⟩
    exact route hk z
  next h => exact (via_junction hk (Nat.pos_of_ne_zero h)).mpr

end Grow.Rooms

end Hex.Honey
