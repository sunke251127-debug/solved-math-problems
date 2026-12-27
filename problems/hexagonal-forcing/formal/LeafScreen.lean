import PortFit

/-! Colour balance is necessary independently of the topology of a patch. -/
namespace Hex.Honey
open Finset

theorem HasPerfect.balanced {A : Finset Pt} (a : HasPerfect A) : Balanced A := by
  classical
  obtain ⟨M,r⟩ := a
  let E := (edges A).filter (fun e => M e.1 e.2)
  have hit {v} (m : v ∈ verts A) : ∃ e ∈ E, net.hit v e := by
    obtain ⟨p,q,f,rfl|rfl⟩ := (live_repr ..).mp m
    · obtain ⟨b,hb⟩ := (r.cover _ _ f).1
      exact ⟨(p,b),mem_filter.mpr ⟨(edge_repr ..).mpr (r.adjacent _ _ hb),hb⟩,Or.inl rfl⟩
    obtain ⟨b,hb⟩ := (r.cover _ _ f).2
    exact ⟨(b,q),mem_filter.mpr ⟨(edge_repr ..).mpr (r.adjacent _ _ hb),hb⟩,Or.inr rfl⟩
  have one {e d : Seg} {v} (a : e ∈ E) (b : d ∈ E) (f : net.hit v e) (g : net.hit v d) :
      e=d := by
    rcases e with ⟨p,q⟩
    rcases d with ⟨s,t⟩
    rcases f with rfl|rfl <;> simp [Net.hit,net,B,W] at g
    · subst s
      exact Prod.ext rfl (r.left _ _ _ (mem_filter.mp a).2 (mem_filter.mp b).2)
    subst t
    exact Prod.ext (r.right _ _ _ (mem_filter.mp a).2 (mem_filter.mp b).2) rfl
  apply colour_eq (E:=E)
  · intro e h
    have u := edges_ends (mem_filter.mp h).1
    exact iff_of_true u.1 u.2
  intro v m
  obtain ⟨x,y,z⟩ := hit m
  refine card_eq_one.mpr ⟨x,?_⟩
  ext t
  rw [mem_filter,mem_singleton]
  exact ⟨fun d => one d.1 y d.2 z,by rintro rfl;exact ⟨y,z⟩⟩

theorem Grow.no_balance {L : List Pt} (e : Seat.evenTest L=false) : ¬HasPerfect L.toFinset :=
  fun h => Bool.noConfusion (e.symm.trans ((Seat.even_iff _).mpr h.balanced))

end Hex.Honey
