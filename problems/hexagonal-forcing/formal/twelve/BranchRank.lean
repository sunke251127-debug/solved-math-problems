import BranchBook

/-! Degree and leaf signatures of the three kinds of frames, before identifying the individual parent choices. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {a b x y z p q : D.Area}
theorem FrameFour.rank (m : FrameFour r h p x) : D.rootData r=(4,4,4,3) := by
  have t := (m.root.seed.add m.one).report m.hubs m.sinks rfl
  have v := (D.in_sinkSet.mp (m.root.root_out m.direct)).1
  rw [t,m.ports,m.one.next_tip,m.size]
  simp [m.direct,v,filter_singleton]

theorem FrameSix.rank (m : FrameSix r a b h x i y p q) :
    D.rootData r=(6,[q,p].count r + 2,
      4 - (({q,p} : Finset D.Area).filter (· ∈ D.sinkSet r)).card,
      2 - (({q,p} : Finset D.Area).filter (· ∈ D.downstream r)).card) := by
  have w := ((m.root.sown m.initial).add m.one).add m.two
  rw [w.report m.hubs m.sinks m.initial,m.ports,m.two.next_tip,
    m.one.next_tip,card_pair m.sep,m.sinks,m.initial]
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,Nat.reduceAdd]

theorem FrameEight.rank (m : FrameEight r h x i y j z p q) :
    D.rootData r=(8,[q,p,r].count r,
      3 - (({q,p} : Finset D.Area).filter (· ∈ D.sinkSet r)).card,0) := by
  have w := (((m.root.sown m.initial).add m.one).add m.two).add m.three
  have u : r ∉ D.sinkSet r := fun v => (D.in_sinkSet.mp v).1 rfl
  rw [w.report m.hubs m.sinks m.initial,m.ports,insert_empty_eq,m.three.next_tip,
    m.two.next_tip,card_singleton,card_empty,add_zero,Nat.zero_sub,← m.sinks]
  have a : ({q,p,r} : Finset D.Area).filter (· ∈ D.sinkSet r)=
      ({q,p} : Finset D.Area).filter (· ∈ D.sinkSet r) := by
    ext i
    by_cases v : i=r
    · simp [v,u]
    simp [v]
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,Nat.reduceAdd]
  rw [a]

end Hex.Honey.World
