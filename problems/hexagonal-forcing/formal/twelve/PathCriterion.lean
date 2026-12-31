import DegreeReserve
import PortExit12
import PathEnd12
import PathSix12

/-! A 22-cell clip of degree two occurs exactly on one of the two paths. The only nonroot candidate is a sink with at least one extra incoming edge. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
theorem path_of_two (a : Optimal D.A 12) (e : (D.clip i).card=22)
    (b : (D.joint i).card=2) :
    Class12 .path6 D.A ∨ Class12 .end8 D.A := by
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=2) a
  obtain ⟨c,m⟩ := D.tree_of_twelve a g
  obtain ⟨_,_,_,u,v,_⟩ := D.one_root (n:=2) (by decide) a g
  have y : (D.figures r).q=c.code.1 := (congrArg Prod.fst m.code).symm
  have z : (D.joint r).card=c.code.2 := (congrArg Prod.snd m.code).symm
  by_cases w : i=r
  · subst i
    have q : (D.figures r).q ≠ 8 := by
      intro l
      have t := (D.optimal_eight (by decide) a g l v).2.2.2.2
      rw [formula,show sizeFormula 4=31 by decide] at t
      omega
    have l : c=.path6 := by
      cases c <;> simp only [Kind12.code] at y z <;> first | rfl | omega
    exact .inl ⟨a,D,rfl,r,l ▸ m⟩
  have f : i ∉ D.hubs := by
    intro h
    have := (D.clip_counts (by decide) a _).2.1 h
    omega
  have t := D.sink_reserve (n:=2) (by decide) a g (D.in_sinkSet.mpr ⟨w,f⟩)
  have p : 2*(D.hubSet r).card+(D.zeroPorts r).card=4 :=
    (D.root_profile (n:=2) (by decide) a g).1
  have l : c=.path6 ∨ c=.end8 := by
    cases c <;> simp only [Kind12.code] at y z <;> first | exact .inl rfl | exact .inr rfl | omega
  rcases l with rfl|rfl
  · exact .inl ⟨a,D,rfl,r,m⟩
  exact .inr ⟨a,D,rfl,r,m⟩

theorem path_two_iff (a : Optimal D.A 12) :
    Class12 .path6 D.A ∨ Class12 .end8 D.A ↔
    ∃ i : D.Area, (D.clip i).card=22 ∧ (D.joint i).card=2 := by
  refine ⟨fun p => ?_,fun ⟨_,h,v⟩ => D.path_of_two a h v⟩
  have use {e : Bool} {j : D.Area} (x : D.OffsetPair j e) :
      (D.clip j).card=22 ∧ (D.joint j).card=2 := by
    have s := (D.clip_counts (by decide) a _).2.2.2 x.center.1
    have n : 2≤(D.joint j).card :=
      one_lt_card.mpr ⟨_,x.left.link,_,x.right.link,x.diff⟩
    refine ⟨s,?_⟩
    by_contra d
    have v := D.fork_of_degree a s (by omega)
    rcases p with w|w
    · obtain ⟨_,u⟩ := Class12.read (D:=D) w
      exact (by cases (Tree12.unique a v u).2)
    obtain ⟨_,u⟩ := Class12.read (D:=D) w
    exact (by cases (Tree12.unique a v u).2)
  rcases p with w|w
  · obtain ⟨_,u⟩ := Class12.read (D:=D) w
    obtain ⟨_,⟨x⟩⟩ := D.path_six12 a u
    exact ⟨_,use x⟩
  obtain ⟨_,u⟩ := Class12.read (D:=D) w
  obtain ⟨_,⟨x⟩⟩ := D.path_end12 a u
  exact ⟨_,use x⟩

end Hex.Honey.World
