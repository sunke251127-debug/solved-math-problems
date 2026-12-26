import OrderMap
import Extrema
import Star

namespace Hex.Honey
open Finset Relation
open scoped Classical

theorem bw (e d : Seg) : net.left e ≠ net.right d := by
  simp [net,B,W]

theorem seg_eq {d e : Seg} (a : net.left d=net.left e) (b : net.right d=net.right e) :
    d=e := Prod.ext (congrArg (fun v : V => v.2) a) (congrArg (fun v : V => v.2) b)

namespace World
variable (D : World)
theorem law : OrderLaw D.le := ⟨D.refl,D.trans,D.anti⟩

def Ends (b : D.Block) := First D.le b ∨ First (Rev D.le) b
noncomputable def inside (b : D.Block) := D.E.filter
  fun e => D.lab (net.left e)=b ∧ D.lab (net.right e)=b
noncomputable def room (b : D.Block) := D.A.filter fun p => corners p ⊆ b.val
variable {b : D.Block} {u v : V} {d e : Seg}

theorem inRoom {p : Pt} : p ∈ D.room b ↔ p ∈ D.A ∧ corners p ⊆ b.val := mem_filter
theorem inInside : e ∈ D.inside b ↔
    e ∈ D.E ∧ D.lab (net.left e)=b ∧ D.lab (net.right e)=b := mem_filter

theorem insub (b : D.Block) : D.inside b ⊆ D.E := filter_subset ..
theorem block_sub (b : D.Block) : b.val ⊆ D.U := fun _ h => (D.labelled.mp h).1
theorem ends_in (h : e ∈ D.inside b) :
    net.left e ∈ b.val ∧ net.right e ∈ b.val :=
  let a := D.inInside.mp h
  let m := edges_ends a.1
  ⟨D.labelled.mpr ⟨m.1,a.2.1⟩,D.labelled.mpr ⟨m.2,a.2.2⟩⟩

theorem incident (m : u ∈ b.val) : ∃ e ∈ D.inside b, net.hit u e := by
  obtain ⟨a,t⟩ := D.labelled.mp m
  obtain ⟨e,h,g⟩ := D.chosen a
  have r := D.matched h
  have l : D.lab (net.left e)=b := by
    rcases g with f|f
    · rwa [f]
    · rwa [r,f]
  exact ⟨e,D.inInside.mpr ⟨D.edge_sub h,l,r.symm.trans l⟩,g⟩

theorem to_same (a : u ∈ b.val) (m : v ∈ b.val) : D.R u v :=
  ((D.same (D.block_sub _ a) (D.block_sub _ m)).mp
   ((D.labelled.mp a).2.trans (D.labelled.mp m).2.symm)).1

theorem walk (P : V → Prop) (step : ∀ d ∈ D.inside b,
    (P (net.left d) → P (net.right d)) ∧ (D.selectedEdge d → P (net.right d) → P (net.left d)))
    (a : u ∈ b.val) (p : P u) (r : D.R u v) (back : D.R v u) : P v := by
  induction r with
  | refl => exact p
  | @tail y z path arc ih =>
    have m := D.arc_sub arc
    have mid := (ReflTransGen.single arc).trans back
    have s := (D.labelled.mp a).2
    have ly := ((D.same (D.block_sub _ a) m.1).mpr ⟨path,mid⟩).symm.trans s
    have lz := ((D.same (D.block_sub _ a) m.2).mpr ⟨.tail path arc,back⟩).symm.trans s
    have py := ih mid
    obtain ⟨d,md,⟨rfl,rfl⟩|⟨g,rfl,rfl⟩⟩ := arc
    · exact (step d (D.inInside.mpr ⟨md,ly,lz⟩)).1 py
    · exact (step d (D.inInside.mpr ⟨md,lz,ly⟩)).2 g py

theorem constant (P : V → Prop) (step : ∀ d ∈ D.inside b,
    (P (net.left d) → P (net.right d)) ∧ (D.selectedEdge d → P (net.right d) → P (net.left d)))
    (a : u ∈ b.val) (p : P u) (m : v ∈ b.val) : P v :=
  D.walk P step a p (D.to_same a m) (D.to_same m a)

theorem good (b : D.Block) : net.Good b.val (D.inside b) := by
  refine ⟨fun e h => ⟨(D.ends_in h).1,(D.ends_in h).2,bw _ _⟩,?_⟩
  intro P step x m h y n
  exact D.constant P (fun d t => ⟨(step d t).mp,fun _ => (step d t).mpr⟩) m h n

theorem lockR (f : First D.le b) (h : e ∈ D.E) (a : net.right e ∈ b.val) :
    net.left e ∈ b.val := by
  have z := D.order_edge h
  rw [(D.labelled.mp a).2] at z
  exact D.labelled.mpr ⟨(edges_ends h).1,f _ z⟩

theorem lockL (f : First (Rev D.le) b) (h : e ∈ D.E) (a : net.left e ∈ b.val) :
    net.right e ∈ b.val := by
  have z := D.order_edge h
  rw [(D.labelled.mp a).2] at z
  exact D.labelled.mpr ⟨(edges_ends h).2,f _ z⟩

theorem third_vertex (t : D.Ends b) (h : e ∈ D.inside b) :
    ∃ v ∈ b.val, v ≠ net.left e ∧ v ≠ net.right e := by
  by_contra! no
  obtain ⟨l,r⟩ := D.ends_in h
  have pair (v) (m : v ∈ b.val) : v=net.left e ∨ v=net.right e :=
    or_iff_not_imp_left.mpr (no v m)
  have many (x) (g : x ∈ b.val) (s : ∀ d ∈ D.E, net.hit x d → d=e) : False := by
    have sub : D.E.filter (net.hit x) ⊆ {e} := by
      intro z m
      obtain ⟨md,f⟩ := mem_filter.mp m
      exact mem_singleton.mpr (s z md f)
    have a := degree_at_least (D.block_sub b g)
    exact (show ¬ (2:ℕ) ≤ 1 by decide) (a.trans ((card_le_card sub).trans (card_singleton _).le))
  rcases t with a|a
  · apply many _ r
    intro d m g
    have z := g.resolve_left (bw _ _)
    exact seg_eq ((pair _ (D.lockR a m (z.symm ▸ r))).resolve_right (bw _ _)) z
  · apply many _ l
    intro d m g
    have z := g.resolve_right (bw _ _).symm
    exact seg_eq z ((pair _ (D.lockL a m (z.symm ▸ l))).resolve_left (bw _ _).symm)

end World
end Hex.Honey
