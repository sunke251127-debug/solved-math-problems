import Sites
import Panel
namespace Hex.Honey.World
open Finset Relation
open scoped Classical
variable (D : World) {b z y : D.Block} {i : D.Area} {c : Bool} {e : Seg}

noncomputable def origin (c : Bool) (e : Seg) := D.lab (endAt c e)
theorem direct (c) (h : e ∈ D.E) : D.view c (D.origin c e) (D.origin (!c) e) := by
  cases c <;> exact D.order_edge h

theorem by_steps (P : D.Block → Prop) (s : ∀ e ∈ D.E, P (D.lab (net.left e)) → P (D.lab (net.right e)))
    (h : D.le y z) (a : P y) : P z := by
  have step (u v) (m : D.arc u v) (p : P (D.lab u)) : P (D.lab v) := by
    obtain ⟨d,g,⟨rfl,rfl⟩|⟨t,rfl,rfl⟩⟩ := m
    · exact s d g p
    · rwa [D.matched t]
  have up (u v) (m : D.R u v) (p : P (D.lab u)) : P (D.lab v) := by
    induction m with
    | refl => exact p
    | tail _ f ih => exact step _ _ f ih
  simpa only [rep_lab] using up _ _ h (by rwa [rep_lab])

theorem descend (c : Bool) (P : D.Block → Prop)
    (step : ∀ e ∈ D.E, P (D.origin (!c) e) → P (D.origin c e))
    (h : D.view c y z) (a : P z) : P y := by
  cases c
  · exact D.by_steps P step h a
  · by_contra n
    exact D.by_steps (fun b => ¬P b) (fun d m g t => g (step d m t)) h n a

theorem cross_zone (c : Bool) (m : e ∈ D.E) (n : D.origin c e ≠ D.origin (!c) e) :
    ∃ j, D.origin c e ∈ D.sites j ∧ D.origin (!c) e ∈ D.sites j := by
  obtain ⟨p,t,g⟩ := mem_edges.mp m
  have h : p ∈ D.rest := by
    refine mem_sdiff.mpr ⟨t,?_⟩
    intro h
    obtain ⟨u,k⟩ := D.terminals.at_all.mp h
    have same (s : Bool) : D.origin s e=u.val :=
      (D.labelled.mp ((D.inRoom.mp k).2 (hit_cell g (end_hit s e)))).2
    exact n ((same c).trans (same _).symm)
  obtain ⟨j,a⟩ := zone_here h
  exact ⟨j,D.atVertex (mem_verts.mpr ⟨p,a,hit_cell g (end_hit ..)⟩),
      D.atVertex (mem_verts.mpr ⟨p,a,hit_cell g (end_hit ..)⟩)⟩

theorem middle_unique (m : b ∈ D.middles i) (j) (h : b ∈ D.sites j) : j=i := by
  obtain ⟨v,mv,e⟩ := D.atSite.mp h
  have a := D.middle_sub m (D.labelled.mpr ⟨D.site_sub j mv,e⟩)
  exact D.split.C.unique (x:=j) (y:=i) mv a

def enclosedPort (c : Bool) (i : D.Area) (b : D.Block) : Prop :=
  b ∈ D.sites i ∧ (b ∈ D.starts (!c) → ¬ Shares (D.ports (!c)) b)

theorem stays_near (m : D.enclosedPort c i b) (a : D.view c y b) : y ∈ D.sites i := by
  refine (D.descend c (D.enclosedPort c i) ?_ a m).1
  intro e g v
  by_cases n : D.origin c e=D.origin (!c) e
  · exact n.symm ▸ v
  have h := D.direct c g
  obtain ⟨j,u,t⟩ := D.cross_zone c g n
  have ns : D.origin (!c) e ∉ D.starts c := fun f =>
    n (mem_minima.mp f _ h)
  have nt : D.origin c e ∉ D.starts (!c) := fun f =>
    n ((mem_minima.mp f _ (D.via_view.mpr h)).symm)
  have z : j=i := by
    rcases D.site_split c v.1 with mid|l|r
    · exact D.middle_unique mid j t
    · exact (ns (D.atPort.mp l).2).elim
    · have p := (D.atPort.mp r).2
      by_contra s
      exact v.2 p ⟨j,i,s,D.atPort.mpr ⟨t,p⟩,r⟩
  exact ⟨z ▸ u,fun f => (nt f).elim⟩

theorem source_in (m : b ∈ D.middles i) (s : y ∈ D.starts c) (a : D.view c y b) :
    y ∈ D.ports c i :=
  D.atPort.mpr ⟨D.stays_near ⟨(D.atMiddle.mp m).1,fun h =>
    ((D.atMiddle.mp m).2 (D.inTops.mpr (D.in_gate h))).elim⟩ a,s⟩

theorem source_sole (m : b ∈ D.ports (!c) i) (u : ¬ Shares (D.ports (!c)) b)
    (s : y ∈ D.starts c) (a : D.view c y b) : y ∈ D.ports c i :=
  D.atPort.mpr ⟨D.stays_near ⟨(D.atPort.mp m).1,fun _ => u⟩ a,s⟩
end Hex.Honey.World
