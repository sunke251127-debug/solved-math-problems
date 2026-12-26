import WorldGraph
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {b : D.Block} {e : Seg}

theorem cut (t : D.Ends b) (h : e ∈ D.inside b) (P : V → Prop)
    (c : ∀ d ∈ (D.inside b).erase e, P (net.left d) ↔ P (net.right d))
    (pl : P (net.left e)) : P (net.right e) := by
  by_contra pr
  obtain ⟨l,r⟩ := D.ends_in h
  have m : D.selectedEdge e := by
    by_contra n
    refine (D.constant (fun x => ¬ P x) ?_ r pr l) pl
    intro d u
    by_cases a : d=e
    · subst d
      exact ⟨fun p => (p pl).elim,fun z => (n z).elim⟩
    have z := not_congr (c d (mem_erase.mpr ⟨a,u⟩))
    exact ⟨z.mp,fun _ => z.mpr⟩
  have un (d : Seg) (a : d ≠ e) (f : D.selectedEdge d) :
      net.left d ≠ net.left e ∧ net.right d ≠ net.right e :=
    ⟨fun z => a (D.chosen_unique f m (.inl z) (.inl rfl)),
     fun z => a (D.chosen_unique f m (.inr z) (.inr rfl))⟩
  obtain ⟨v,mv,vl,vr⟩ := D.third_vertex t h
  have a : P v ∨ v=net.right e := by
    refine D.constant (fun x => P x ∨ x=net.right e) ?_ l (.inl pl) mv
    intro d u
    by_cases a : d=e
    · subst d
      exact ⟨fun _ => .inr rfl,fun _ _ => .inl pl⟩
    have z := c d (mem_erase.mpr ⟨a,u⟩)
    exact ⟨fun p => .inl (z.mp (p.resolve_right (bw _ _))),
      fun f p => .inl (z.mpr (p.resolve_right (un d a f).2))⟩
  have q : P (net.right e) ∧ net.right e ≠ net.left e := by
    refine D.constant (fun x => P x ∧ x ≠ net.left e) ?_ mv ⟨a.resolve_right vr,vl⟩ r
    intro d u
    by_cases da : d=e
    · subst d
      exact ⟨fun p => (p.2 rfl).elim,fun _ p => (pr p.1).elim⟩
    have z := c d (mem_erase.mpr ⟨da,u⟩)
    exact ⟨fun p => ⟨z.mp p.1,(bw _ _).symm⟩,fun f p => ⟨z.mpr p.1,(un d da f).1⟩⟩
  exact pr q.1

theorem bridgeless (t : D.Ends b) (h : e ∈ D.inside b) :
    net.Connects b.val ((D.inside b).erase e) := by
  intro P c
  apply (D.good b).conn P
  intro d m
  by_cases g : d=e
  · subst d
    exact ⟨D.cut t h P c,fun p => by
      by_contra n
      exact D.cut t h (fun x => ¬ P x) (fun _ e => not_congr (c _ e)) n p⟩
  exact c _ (mem_erase.mpr ⟨g,m⟩)

theorem on_rim (t : D.Ends b) (h : e ∈ D.inside b) :
    ∃ L ⊆ D.A, rim L ⊆ D.inside b ∧ e ∈ rim L := by
  obtain ⟨X,m,g⟩ := (D.good b).on_cycle (D.rep_in b) h (D.bridgeless t h)
  obtain ⟨L,n,rfl⟩ := D.flat.fill _ (D.rep_active b) (Net.lift_cycle (D.good b) (D.insub b) m)
  exact ⟨L,n,(Net.mem_cycles.mp m).1,g⟩
end Hex.Honey.World
