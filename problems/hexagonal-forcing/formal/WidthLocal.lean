import ChartWidth
import LocalMinors

/-! Transfer the three finite lower certificates to arbitrary cell sets. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

open LocalMinors

theorem width_two (a : A.Nonempty) : 2 ≤ treewidth A := by
  obtain ⟨p,m⟩ := a
  have q : Congruent {0} {p} := Congruent.pose_iff.mpr ⟨⟨p,0,false⟩,by simp [Pose.map,Chart.rot]⟩
  exact width_ring.trans (q.treewidth_eq.le.trans (width_mono (singleton_subset_iff.mpr m)))

theorem width_three (a : (buried A).Nonempty) : 3 ≤ treewidth A := by
  obtain ⟨v,m⟩ := a
  have h := in_buried.mp m
  obtain ⟨p,b,c⟩ := mem_verts.mp (star_pos.mp (by omega : 0 < starV A v))
  obtain ⟨i,rfl⟩ := mem_corners.mp c
  obtain ⟨u,w⟩ := (star_full b i).mp h
  have sub : adj3 p i ⊆ A := insert_subset b (insert_subset u (singleton_subset_iff.mpr w))
  let L := Chart.base (c:= !tint i) p i (by simp)
  have r : L.f 0=p := by
    change p+Chart.rot i 0 = _
    rw [show ∀ j : I, Chart.rot j 0=0 by decide +kernel,add_zero]
  have q : Congruent (adj3 0 0) (adj3 p i) := by
    refine ⟨_,L,?_⟩
    rw [L.triple_map,r,show L.a 0=i from (show ∀ j : I, j+0=j by decide +kernel) i]
  exact width_triple.trans (q.treewidth_eq.le.trans (width_mono sub))

theorem width_four (a : (enclosed A A).Nonempty) : 4 ≤ treewidth A := by
  obtain ⟨p,m⟩ := a
  obtain ⟨b,c⟩ := in_enclosed.mp m
  have sub : rosette p ⊆ A := insert_subset b (fun _ z => c.side (mem_nbr.mp z))
  have q : Congruent (rosette 0) (rosette p) := by
    refine Congruent.pose_iff.mpr ⟨⟨p,0,false⟩,?_⟩
    simp [rosette,nbr,Pose.map,Chart.rot,image_image,Function.comp_def]
  exact width_wheel.trans (q.treewidth_eq.le.trans (width_mono sub))

theorem Flat.width_iff (a : Flat A) : treewidth A ≤ 3 ↔ enclosed A A=∅ := by
  constructor
  · intro h
    exact not_nonempty_iff_eq_empty.mp (fun n => (by have := width_four n;omega))
  · intro h
    simpa [h] using a.width_upper

theorem Flat.exact_four (a : Flat A) (b : (enclosed A A).card=1) : treewidth A=4 := by
  have l := width_four (card_pos.mp (by omega : 0 < (enclosed A A).card))
  have u := a.width_upper
  omega

end Hex.Honey
