import Patterns.LocalContinuity

/-!
# Attainment of the capped bulk infimum

The compact comparison set does not include x=0 or x=1, even for
an arbitrarily large upper weight bound. The value 1 is adjoined
explicitly. Below 1 the infimum has an interior minimizing radius.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density Set Filter Topology

def bulkValues (P : ℕ) (z : ℝ) :=
  insert 1 {y | ∃ p ≥ P, ∃ x ∈ Ioo 0 1, profile p x z = y}

def bulk (P : ℕ) (z : ℝ) := sInf (bulkValues P z)

def compactValues (P : ℕ) (U z : ℝ) :=
  insert 1 (⋃ p ∈ candidates P U, (fun x => profile p x z) '' radii p U)

variable {P p : ℕ} {x z U y : ℝ}

theorem profile_radius (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    ContinuousAt (fun r => profile p r z) x :=
  (profile_continuous hp hx hz).comp (f := fun r => (r,z))
    (continuousAt_id.prodMk continuousAt_const)

theorem profile_weight (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    ContinuousAt (profile p x) z :=
  (profile_continuous hp hx hz).comp (f := fun t => (x,t))
    (continuousAt_const.prodMk continuousAt_id)

theorem compact_values (P : ℕ) (hz : 0 < z) (hu : z ≤ U) :
    IsCompact (compactValues P U z) := by
  apply IsCompact.insert
  apply (candidates_finite P U).isCompact_biUnion
  intro p hp
  apply isCompact_Icc.image_of_continuousOn
  intro x hx
  exact (profile_radius ((show 0 < 14 by decide).trans_le hp.2.1)
    (radii_inside (hz.trans_le hu) hx) hz).continuousWithinAt

theorem compact_subset (P : ℕ) (z : ℝ) (hu : 0 < U) :
    compactValues P U z ⊆ bulkValues P z := by
  rintro y (rfl|hy)
  · exact .inl rfl
  obtain ⟨p,hm⟩ := mem_iUnion.mp hy
  obtain ⟨hp,x,hx,rfl⟩ := mem_iUnion.mp hm
  exact .inr ⟨p,hp.1,x,radii_inside hu hx,rfl⟩

theorem low_subset (hp : 1 ≤ P) (hz : 0 < z) (hu : z ≤ U)
    (hy : y ∈ bulkValues P z) (hl : y ≤ 1) : y ∈ compactValues P U z := by
  rcases hy with rfl|⟨p,hp',x,hx,rfl⟩
  · exact .inl rfl
  obtain ⟨hc,hr⟩ := dip_location hp hp' hx hz hu hl
  exact .inr (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hc,x,hr,rfl⟩⟩)

theorem least_bulk (hp : 1 ≤ P) (hz : 0 < z) : IsLeast (bulkValues P z) (bulk P z) := by
  obtain ⟨a,ha⟩ := (compact_values P hz le_rfl).exists_isLeast ⟨1,.inl rfl⟩
  have hh : IsLeast (bulkValues P z) a := by
    refine ⟨compact_subset P z hz ha.1,?_⟩
    intro y hy
    rcases le_total y 1 with h|h
    · exact ha.2 (low_subset hp hz le_rfl hy h)
    exact (ha.2 (.inl rfl)).trans h
  rwa [bulk,hh.csInf_eq]

theorem compact_least (hp : 1 ≤ P) (hz : 0 < z) (hu : z ≤ U) :
    IsLeast (compactValues P U z) (bulk P z) := by
  have hh := least_bulk hp hz
  exact ⟨low_subset hp hz hu hh.1 (hh.2 (.inl rfl)),
    fun _ hy => hh.2 (compact_subset P z (hz.trans_le hu) hy)⟩

theorem bulk_le_one (hp : 1 ≤ P) (hz : 0 < z) : bulk P z ≤ 1 :=
  (least_bulk hp hz).2 (.inl rfl)

theorem bulk_le (hp : 1 ≤ P) (hz : 0 < z) (hp' : P ≤ p) (hx : x ∈ Ioo 0 1) :
    bulk P z ≤ profile p x z := (least_bulk hp hz).2 (.inr ⟨p,hp',x,hx,rfl⟩)

theorem bulk_pos (hp : 1 ≤ P) (hz : 0 < z) : 0 < bulk P z := by
  rcases (least_bulk hp hz).1 with h|⟨p,hp',x,hx,h⟩
  · exact h.symm ▸ one_pos
  rw [← h]
  exact profile_pos (hp.trans hp') hx hz

theorem bulk_dip (hp : 1 ≤ P) (hz : 0 < z) (hl : bulk P z < 1) :
    ∃ p ∈ candidates P z, ∃ x ∈ radii p z, profile p x z = bulk P z := by
  rcases (least_bulk hp hz).1 with h|⟨p,hp',x,hx,h⟩
  · exact (hl.ne h).elim
  obtain ⟨hc,hr⟩ := dip_location hp hp' hx hz le_rfl (h.trans_le hl.le)
  exact ⟨p,hc,x,hr,h⟩

end Patterns.Weighted.LocalAxis
