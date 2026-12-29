import TwelveRows

/-! With an eight-port root the two ordinary hubs cover three targets. Exactly one target is shared. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

theorem pull_root (h : insert r (D.sinkSet r)={r,i,j}) (x : r≠i) (y : r≠j) :
    D.sinkSet r={i,j} := by
  apply Subset.antisymm
  · intro l m
    have t : l ∈ insert r (D.sinkSet r) := mem_insert_of_mem m
    rw [h,mem_insert] at t
    exact t.resolve_left (D.in_sinkSet.mp m).1
  intro l m
  have t : l ∈ insert r (D.sinkSet r) := by rw [h];exact mem_insert_of_mem m
  exact (mem_insert.mp t).resolve_left (by
    rw [mem_insert,mem_singleton] at m
    exact fun e => (m.elim (fun g => x (e.symm.trans g)) (fun g => y (e.symm.trans g))))

namespace Rooted
variable {D} (s : D.Rooted r)
include s

theorem dual_cover (p : 1<Fintype.card D.Area) (w : D.hubSet r={i,j})
    (d : D.downstream r=∅) :
    D.downstream i ∪ D.downstream j=insert r (D.sinkSet r) := by
  refine Subset.antisymm (union_subset (s.from_hub i) (s.from_hub j)) ?_
  have f {x} (h : x ∈ D.hubSet r) {y} (a : y ∈ D.downstream x) :
      y ∈ D.downstream i ∪ D.downstream j := by
    rw [w,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_union_left _ a
    exact mem_union_right _ a
  intro l m
  rcases mem_insert.mp m with e|h
  · subst l
    have q := (D.joint_degree r).1
    rw [d,card_empty,add_zero] at q
    obtain ⟨x,u⟩ := card_pos.mp (q.symm ▸ card_pos.mpr (D.joint_exists p r) :
      0 < (D.upstream r).card)
    exact f (s.root_in u) (s.reverse_flow.mp u)
  rcases s.feeder p h with a|⟨x,g,a⟩
  · rw [d] at a
    exact (notMem_empty _ a).elim
  exact f g a

theorem eight_options (p : 1<Fintype.card D.Area) (h : (D.hubSet r).card=2)
    (e : (D.sinkSet r).card=2) (d : D.downstream r=∅) :
    ((D.joint r).card=1 ∧ D.Layout12 r .end8) ∨
    ((D.joint r).card=2 ∧ D.Layout12 r .middle8) := by
  obtain ⟨a,b,l,w⟩ := card_eq_two.mp h
  have u := s.dual_cover p w d
  have c : (D.downstream a ∪ D.downstream b).card=3 := by
    rw [u,card_insert_of_notMem (show r ∉ D.sinkSet r from
      fun m => (D.in_sinkSet.mp m).1 rfl),e]
  obtain ⟨x,y,z,f,g,n,v,t,q⟩ := D.paired_cover
    (s.hub_out p (show a ∈ D.hubSet r by rw [w];simp)).1
    (s.hub_out p (show b ∈ D.hubSet r by rw [w];simp)).1 c
  have eq := u.symm.trans q
  have m : r ∈ ({x,y,z} : Finset D.Area) := by rw [← eq];simp
  have deg := (D.joint_degree r).1
  rw [s.arrows_to_root,w,filter_insert,filter_singleton,v,t,d,card_empty,add_zero] at deg
  rw [mem_insert,mem_insert,mem_singleton] at m
  rcases m with mx|my|mz
  · subst x
    simp [l] at deg
    exact .inr ⟨deg.symm,a,b,y,z,w,D.pull_root eq f g,d,v,t⟩
  · subst y
    simp [f.symm,n] at deg
    rw [insert_comm x r] at eq
    exact .inl ⟨deg.symm,a,b,x,z,w,D.pull_root eq f.symm n,d,v,t⟩
  subst z
  simp [g.symm,n.symm] at deg
  rw [pair_comm y r,insert_comm x r] at eq
  rw [pair_comm a b] at w
  exact .inl ⟨deg.symm,b,a,x,y,w,D.pull_root eq g.symm n.symm,d,t,v⟩

end Rooted

end Hex.Honey.World
