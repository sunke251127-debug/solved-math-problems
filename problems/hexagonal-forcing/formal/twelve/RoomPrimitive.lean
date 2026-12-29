import RoomInside

/-! Inspect all even proper subsets. The closure test here is performed on the small representative, independently of its neighbours. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

private theorem check0 : Indecomposable ([(0,0),(0,1)] : List Pt).toFinset := by decide +kernel
private theorem check1 : Indecomposable ([(0,0),(0,1),(0,2),(1,-1)] : List Pt).toFinset := by decide +kernel
private theorem check2 : Indecomposable ([(0,0),(0,1),(1,-1),(1,0)] : List Pt).toFinset := by decide +kernel
private theorem check3 : Indecomposable ([(0,0),(0,1),(1,-1),(1,1)] : List Pt).toFinset := by decide +kernel
private theorem check4 : Indecomposable ([(0,0),(0,1),(0,2),(0,3),(1,-1),(1,3)] : List Pt).toFinset := by decide +kernel
private theorem check5 : Indecomposable ([(0,0),(0,1),(0,2),(1,-1),(1,0),(1,2)] : List Pt).toFinset := by decide +kernel
private theorem check6 : Indecomposable ([(0,0),(0,1),(1,-3),(1,-1),(2,-3),(2,-2)] : List Pt).toFinset := by decide +kernel

theorem all_primitive (L) (h : L ∈ Rooms.forms) : Indecomposable L.toFinset := by
  simp only [Rooms.forms,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6

end Grow.Rooms

end Hex.Honey
