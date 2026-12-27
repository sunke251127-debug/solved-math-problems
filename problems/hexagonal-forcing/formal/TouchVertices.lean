import ExactWidth
import ShapeBank

/-! Each incidence in the region tree determines a distinct buried
vertex. This is an area-dependent estimate before imposing optimality. -/
namespace Hex.Honey
open Finset
open scoped Classical

namespace World
variable (D : World)

theorem touch_vertex (i : D.Area) (b : D.Gate) (z : D.split.adjacent i b) :
    ∃ v ∈ buried D.A, v ∈ verts (D.split.C.set i) ∧ v ∈ verts (D.split.T.set b) := by
  obtain ⟨p,y⟩ := card_pos.mp ((contact_pos (D.diff i b)).mpr z)
  obtain ⟨g,t⟩ := mem_filter.mp y
  obtain ⟨s,d⟩ := ((D.end_runs (D.gate b) (D.area_sub i) (D.diff i b)).run g t).2.2
  simp only [turn,Bool.and_eq_true,true_bits] at d
  refine ⟨corner p s,in_buried.mpr ((star_full (D.area_sub i g) s).mpr
    ⟨D.room_sub _ d.1,D.room_sub _ d.2⟩),mem_verts.mpr ⟨_,g,mem_corners.mpr ⟨s,rfl⟩⟩,?_⟩
  exact mem_verts.mpr ⟨_,d.1,(corner_cell ..).mpr (.inr (.inl rfl))⟩

theorem touch_bound [Nonempty D.Area] :
    Fintype.card D.Area+Fintype.card D.Gate ≤ (buried D.A).card+1 := by
  choose f z using fun e : D.split.incidences =>
    D.touch_vertex _ _ ((D.split.inc e.val).mp e.property)
  have inj : Function.Injective f := by
    intro a b g
    have h := (z a).2
    rw [g] at h
    exact Subtype.ext (Prod.ext (D.split.C.unique h.1 (z b).2.1)
      (D.split.T.unique h.2 (z b).2.2))
  have s : univ.image f ⊆ buried D.A := by
    intro v m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact (z x).1
  have h := card_le_card s
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,D.split.incident_count] at h
  rw [← D.tree_count]
  omega

theorem buried_lower (a : 2 ≤ forcing D.A) :
    20*forcing D.A ≤ (buried D.A).card+2*D.A.card+10 := by
  have l := D.firm (witness_iff D.A)
  letI := D.area_non a l
  have t := D.gates_lower a l
  have y := D.coarser.2
  have z := D.touch_bound
  omega
end World

theorem fringe_bound {A : Finset Pt} (x : Hexagonal A) (p : HasPerfect A)
    (q : 2 ≤ forcing A) :
    (coat A ∅).card+20*forcing A ≤ 4*A.card+14 := by
  obtain ⟨M,y⟩ := p
  have h := flat_iff_holeFree.mpr x
  let D : World := ⟨A,M,h,y⟩
  have z : 20*forcing A ≤ (buried A).card+2*A.card+10 := D.buried_lower q
  have e := h.charge_bound (disjoint_empty_right A)
  have g := chi_span A
  rw [h.chi_eq] at g
  have a := h.shell.1
  have b := per_all A
  omega

end Hex.Honey
