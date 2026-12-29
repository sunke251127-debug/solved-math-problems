import GraftLaws

/-! All eleven shapes of the directed incidence tree on seven areas, in leaf-signature order. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

/-- In the six-port case, direct and indirect specify which arm extends. -/
inductive Branch16 where
  | four | evenSix | chainSix | forkSix | directSix | indirectSix | starSix
  | chainEight | forkEight | pairEight | starEight
deriving DecidableEq, Repr

def Branch16.code : Branch16 → RootData
  | .four => (4,4,4,3)
  | .evenSix => (6,2,2,0)
  | .chainSix => (6,2,2,1)
  | .forkSix => (6,2,3,1)
  | .directSix => (6,3,3,1)
  | .indirectSix => (6,3,3,2)
  | .starSix => (6,4,4,2)
  | .chainEight => (8,1,1,0)
  | .forkEight => (8,1,2,0)
  | .pairEight => (8,2,2,0)
  | .starEight => (8,3,3,0)

theorem Branch16.injects : Function.Injective Branch16.code := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

theorem Branch16.in_rows (b : Branch16) : b.code ∈ rows16 := by
  cases b <;> decide

/-- The four neighbours of the root are sinks. Exactly one, p, continues. -/
structure FrameFour (r h p x : D.Area) : Prop where
  root : D.Rooted r
  ports : (D.figures r).q=4
  size : (D.downstream r).card=4
  one : Graft r (D.downstream r) h p x
  direct : p ∈ D.downstream r
  hubs : D.hubSet r={h}
  sinks : D.sinkSet r=insert x (D.downstream r)

/-- Two direct sinks a,b and two grafts with parents p,q. -/
structure FrameSix (r a b h x i y p q : D.Area) : Prop where
  root : D.Rooted r
  ports : (D.figures r).q=6
  initial : D.downstream r={a,b}
  sep : a≠b
  one : Graft r {a,b} h p x
  two : Graft r {x,a,b} i q y
  hubs : D.hubSet r={i,h}
  sinks : D.sinkSet r={y,x,a,b}

/-- The first hub has to hit the root. Subsequent hubs have parents p,q. -/
structure FrameEight (r h x i y j z p q : D.Area) : Prop where
  root : D.Rooted r
  ports : (D.figures r).q=8
  initial : D.downstream r=∅
  one : Graft r ∅ h r x
  two : Graft r {x} i p y
  three : Graft r {y,x} j q z
  hubs : D.hubSet r={j,i,h}
  sinks : D.sinkSet r={z,y,x}

def Formation16 (r : D.Area) : Branch16 → Prop
  | .four => ∃ h p x, FrameFour r h p x
  | .evenSix => ∃ a b h x i y, FrameSix r a b h x i y a b
  | .chainSix => ∃ a b h x i y, FrameSix r a b h x i y a x
  | .forkSix => ∃ a b h x i y, FrameSix r a b h x i y a a
  | .directSix => ∃ a b h x i y, FrameSix r a b h x i y a r
  | .indirectSix => ∃ a b h x i y, FrameSix r a b h x i y r x
  | .starSix => ∃ a b h x i y, FrameSix r a b h x i y r r
  | .chainEight => ∃ h x i y j z, FrameEight r h x i y j z x y
  | .forkEight => ∃ h x i y j z, FrameEight r h x i y j z x x
  | .pairEight => ∃ h x i y j z, FrameEight r h x i y j z x r
  | .starEight => ∃ h x i y j z, FrameEight r h x i y j z r r

end Hex.Honey.World
