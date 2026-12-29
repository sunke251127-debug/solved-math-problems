import TwelveRows

/-! With a six-port root the other hub either feeds the root or shares a sink with it. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

namespace Rooted
variable {D} (s : D.Rooted r)
include s

theorem sole_cover (p : 1<Fintype.card D.Area) (w : D.hubSet r={i}) :
    D.sinkSet r ⊆ D.downstream r ∪ D.downstream i := by
  intro j m
  rw [mem_union]
  rcases s.feeder p m with a|⟨l,b,c⟩
  · exact .inl a
  rw [w,mem_singleton] at b
  exact .inr (b ▸ c)

theorem six_options (p : 1<Fintype.card D.Area) (h : (D.hubSet r).card=1)
    (e : (D.sinkSet r).card=3) (d : (D.downstream r).card=2) :
    ((D.joint r).card=2 ∧ D.Layout12 r .path6) ∨
    ((D.joint r).card=3 ∧ D.Layout12 r .fork6) := by
  obtain ⟨i,w⟩ := card_eq_one.mp h
  have b := (s.hub_out p (show i ∈ D.hubSet r by rw [w];simp)).1
  have u := s.sole_cover p w
  have z := (D.joint_degree r).1
  rw [s.arrows_to_root,w,d,filter_singleton] at z
  by_cases a : r ∈ D.downstream i
  · simp [a] at z
    obtain ⟨y,n,v⟩ := D.second_of_pair b a
    obtain ⟨b,x,_,g⟩ := card_eq_two.mp d
    have f : y ∈ D.sinkSet r := (mem_insert.mp
      (s.from_hub i (show y ∈ D.downstream i by rw [v];simp))).resolve_left n.symm
    have l : D.sinkSet r={b,x,y} := by
      ext j
      rw [mem_insert,mem_insert,mem_singleton]
      constructor
      · intro m
        have u' := u m
        rw [mem_union,g,v,mem_insert,mem_insert,mem_singleton,mem_singleton] at u'
        have := (D.in_sinkSet.mp m).1
        tauto
      rintro (rfl|rfl|rfl)
      · exact s.root_out (by rw [g];simp)
      · exact s.root_out (by rw [g];simp)
      exact f
    exact .inr ⟨z.symm,i,b,x,y,w,l,g,v⟩
  simp [a] at z
  have l : D.downstream r ∪ D.downstream i=D.sinkSet r := by
    refine Subset.antisymm (union_subset s.root_out ?_) u
    intro j m
    exact (mem_insert.mp (s.from_hub i m)).resolve_left (fun eq => a (eq ▸ m))
  obtain ⟨t,x,y,_,_,_,g,f,h⟩ := D.paired_cover d b (by rw [l,e])
  exact .inl ⟨z.symm,i,t,x,y,w,l.symm.trans h,g,f⟩

end Rooted

end Hex.Honey.World
