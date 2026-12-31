import BranchPick

/-! The growth lemma supplies all six missing areas, for each root profile. The initial outward neighbours are included before the first graft. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {a b x y z p q : D.Area}
namespace Rooted
variable (s : D.Rooted r)
include s

theorem reach_four (n : 1<Fintype.card D.Area) (u : (D.hubSet r).card=1)
    (v : (D.sinkSet r).card=5) (c : (D.figures r).q=4)
    (size : (D.downstream r).card=4) (up : (D.upstream r).card=0) :
    ∃ t, Formation16 r t := by
  obtain ⟨h,p,x,f⟩ := s.seed.can_grow n (by omega)
  have d : p≠r := by
    intro w
    subst p
    have j : h ∈ D.upstream r := s.reverse_flow.mpr
      (show r ∈ D.downstream h by rw [f.pair];simp)
    rw [card_eq_zero.mp up] at j
    exact notMem_empty _ j
  obtain ⟨a,b⟩ := (s.seed.add f).complete
    (by rw [s.seed.next_hub f,card_empty,u])
    (by rw [f.next_tip,size,v])
  exact ⟨.four,h,p,x,s,c,size,f,(mem_insert.mp f.base).resolve_left d,a,b⟩

theorem reach_six (n : 1<Fintype.card D.Area) (u : (D.hubSet r).card=2)
    (v : (D.sinkSet r).card=4) (c : (D.figures r).q=6)
    (size : (D.downstream r).card=2) : ∃ t, Formation16 r t := by
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp size
  have t := s.sown e
  obtain ⟨h,p,x,f⟩ := t.can_grow n (by rw [← e];omega)
  have w := t.add f
  obtain ⟨i,q,y,g⟩ := w.can_grow n (by rw [f.next_tip,← e];omega)
  obtain ⟨l,k⟩ := (w.add g).complete
    (by rw [w.next_hub g,t.next_hub f,card_empty,u])
    (by rw [g.next_tip,f.next_tip,← e,size,v])
  exact (show FrameSix r a b h x i y p q from ⟨s,c,e,ab,f,g,l,k⟩).pick

theorem reach_eight (n : 1<Fintype.card D.Area) (u : (D.hubSet r).card=3)
    (v : (D.sinkSet r).card=3) (c : (D.figures r).q=8)
    (size : (D.downstream r).card=0) : ∃ t, Formation16 r t := by
  have e := card_eq_zero.mp size
  have t := s.sown e
  obtain ⟨h,o,x,f⟩ := t.can_grow n (by rw [card_empty,v];decide)
  have a : o=r := by simpa using f.base
  subst o
  have w := t.add f
  obtain ⟨i,p,y,g⟩ := w.can_grow n (by rw [f.next_tip,card_empty,v];decide)
  have d := w.add g
  obtain ⟨j,q,z,l⟩ := d.can_grow n (by rw [g.next_tip,f.next_tip,card_empty,v];decide)
  obtain ⟨a,b⟩ := (d.add l).complete
    (by rw [d.next_hub l,w.next_hub g,t.next_hub f,card_empty,u])
    (by rw [l.next_tip,g.next_tip,f.next_tip,card_empty,v])
  exact (show FrameEight r h x i y j z p q from ⟨s,c,e,f,g,l,a,b⟩).pick

end Rooted

end Hex.Honey.World
