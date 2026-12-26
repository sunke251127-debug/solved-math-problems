import NearOrder
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {b : D.Block} {i : D.Area} {c : Bool}

theorem side_change (t : D.Ends b) (a : b ∈ D.sites i) :
    ∃ e ∈ edges i.val, ¬(D.lab (net.left e)=b ↔ D.lab (net.right e)=b) := by
  obtain ⟨v,g,h⟩ := D.atSite.mp a
  obtain ⟨p,m,n⟩ := mem_verts.mp g
  by_contra! all
  let P := fun u => D.lab u=b
  have z := on_cell (p:=p) P (fun e x => all e (mem_edges.mpr ⟨p,m,x⟩))
  have d := D.diff i ⟨b,D.inTops.mpr t⟩
  apply disjoint_left.mp d m
  apply D.inRoom.mpr
  have sub := D.area_sub i m
  refine ⟨sub,fun w y => D.labelled.mpr ⟨mem_verts.mpr ⟨p,sub,y⟩,?_⟩⟩
  exact (z w y).mpr ((z v n).mp h)

theorem incoming (a : b ∈ D.ports (!c) i) :
    ∃ y ∈ D.sites i, y ≠ b ∧ D.view c y b := by
  obtain ⟨m,h⟩ := D.atPort.mp a
  obtain ⟨e,n,g⟩ := D.side_change (D.in_gate h) m
  have le := D.direct c (edges_mono (D.area_sub i) n)
  have k : ¬(D.origin c e=b ↔ D.origin (!c) e=b) := by
    cases c
    · exact fun x => g x.symm
    · exact g
  have l : D.origin c e ≠ b := by
    intro u
    rw [u] at le
    have t := mem_minima.mp h _ (D.via_view.mpr le)
    exact k ⟨fun _ => t,fun _ => u⟩
  have r : D.origin (!c) e=b := by
    by_contra x
    exact k (iff_of_false l x)
  rw [r] at le
  exact ⟨D.origin c e,D.atVertex ((v_iff ..).mpr ⟨e,n,end_hit ..⟩),l,le⟩

theorem from_start (c) (a : b ∈ D.middles i) : ∃ s ∈ D.ports c i, D.view c s b := by
  obtain ⟨s,m,h⟩ := (D.law_view c).ancestor b
  exact ⟨s,D.source_in a m h,h⟩

theorem local_source (c) (h : b ∈ D.middles i ∨ b ∈ D.ports (!c) i) :
    ∃ s ∈ D.ports c i, D.view c s b := by
  rcases h with a|a
  · exact D.from_start c a
  obtain ⟨y,m,n,u⟩ := D.incoming a
  rcases D.site_split c m with t|t|t
  · obtain ⟨s,k,v⟩ := D.from_start c t
    exact ⟨s,k,(D.law_view c).trans _ _ _ v u⟩
  · exact ⟨y,t,u⟩
  · exact (n (mem_minima.mp (D.atPort.mp t).2 _ (D.via_view.mpr u)).symm).elim
end Hex.Honey.World
