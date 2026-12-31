import GrowthCode

/-! Growth orders may be compared or commuted without changing the underlying directed tree. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {U V W : Finset D.Area} {p x y z : D.Area} {L : List D.Area}
variable {a b c : D.Area}

theorem Graft.skip (g : Graft r (insert y V) h p x) (n : p≠y) :
    Graft r V h p x := by
  refine ⟨g.hub,g.tip,fun e => g.fresh (mem_insert_of_mem e),?_,g.pair⟩
  have z := g.base
  simp only [mem_insert] at z ⊢
  tauto

theorem Graft.delay (g : Graft r V h p x) (n : x≠y) :
    Graft r (insert y V) h p x := by
  refine ⟨g.hub,g.tip,?_,?_,g.pair⟩
  · simp only [mem_insert,not_or]
    exact ⟨n,g.fresh⟩
  exact insert_subset_insert r (subset_insert y V) g.base

theorem Graft.swap_children (g : Graft r (insert y V) h p x) : y≠x :=
  fun e => g.fresh (mem_insert.mpr (.inl e.symm))

theorem Growth.next_hub (w : Growth r U V L) (g : Graft r V h p x) :
    (insert h U).card=U.card+1 := card_insert_of_notMem (w.new_hub g)

theorem Graft.next_tip (g : Graft r V h p x) :
    (insert x V).card=V.card+1 := card_insert_of_notMem g.fresh

theorem Growth.complete (w : Growth r U V L)
    (m : U.card=(D.hubSet r).card) (n : V.card=(D.sinkSet r).card) :
    D.hubSet r=U ∧ D.sinkSet r=V :=
  ⟨(eq_of_subset_of_card_le w.hub m.ge).symm,
   (eq_of_subset_of_card_le w.sink n.ge).symm⟩

theorem Rooted.sown (s : D.Rooted r) (e : D.downstream r=V) :
    Growth r ∅ V [] := e ▸ s.seed

theorem Growth.report (w : Growth r U V L)
    (e : D.hubSet r=U) (l : D.sinkSet r=V) (u : D.downstream r=W) :
    D.rootData r=((D.figures r).q,L.count r+W.card,
      V.card-(L.toFinset.filter (· ∈ V)).card,
      W.card-(L.toFinset.filter (· ∈ W)).card) := by
  subst U V W
  have t (S A : Finset D.Area) : (S \ A).card=S.card-(A.filter (· ∈ S)).card := by
    have m : (S \ A) ∪ (A.filter (· ∈ S))=S := by ext; simp; tauto
    have d : Disjoint (S \ A) (A.filter (· ∈ S)) := by
      exact disjoint_left.mpr fun _ v w => (mem_sdiff.mp v).2 (mem_filter.mp w).1
    have := card_union_of_disjoint d
    rw [m] at this
    omega
  rw [w.code,t,t]

end Hex.Honey.World
