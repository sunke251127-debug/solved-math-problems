import BranchBook

/-! Exchanging two independent growth steps, and interchanging the two direct neighbours. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {a b x y z p q : D.Area}
theorem FrameSix.turn (m : FrameSix r a b h x i y p q) :
    FrameSix r b a h x i y p q := by
  have e : ({a,b} : Finset D.Area)={b,a} := by ext; simp [or_comm]
  exact ⟨m.root,m.ports,m.initial.trans e,m.sep.symm,e ▸ m.one,
    by rw [← e];exact m.two,m.hubs,by rw [← e];exact m.sinks⟩

theorem FrameSix.late (m : FrameSix r a b h x i y p q) (v : q≠x) :
    FrameSix r a b i y h x q p := by
  refine ⟨m.root,m.ports,m.initial,m.sep,m.two.skip v,
    m.one.delay m.two.swap_children,?_,?_⟩
  · rw [m.hubs]
    ext
    simp [or_comm]
  rw [m.sinks,insert_comm y x]

theorem FrameEight.begin (m : FrameEight r h x i y j z r q) :
    FrameEight r i y h x j z r q := by
  have v := (D.in_sinkSet.mp m.one.tip).1
  have e : ({y,x} : Finset D.Area)={x,y} := by ext; simp [or_comm]
  refine ⟨m.root,m.ports,m.initial,m.two.skip v.symm,
    m.one.delay (fun v => m.two.fresh (mem_singleton.mpr v.symm)),by rw [← e];exact m.three,?_,?_⟩
  · rw [m.hubs]
    ext
    simp [or_comm]
  rw [m.sinks,e]

theorem FrameEight.late (m : FrameEight r h x i y j z p q) (v : q≠y) :
    FrameEight r h x j z i y q p := by
  refine ⟨m.root,m.ports,m.initial,m.one,m.three.skip v,
    m.two.delay m.three.swap_children,?_,?_⟩
  · rw [m.hubs,insert_comm j i]
  rw [m.sinks,insert_comm z y]

end Hex.Honey.World
