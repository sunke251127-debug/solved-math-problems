import SpotTable

/-! Each of the seven listed windows is itself enough for a Hall certificate. No global matching is used in the test. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

set_option maxHeartbeats 14000000
set_option maxRecDepth 9000

def fits (u : Piece) :=
  Cert (u.1.toFinset ∪ u.2.toFinset) u.1.toFinset ∧ u.2.toFinset ⊆ halo u.1.toFinset

instance fitsDec (u : Piece) : Decidable (fits u) := by
  unfold fits
  infer_instance

private theorem case0 : fits ([(0,0),(0,1)],[(1,0)]) := by
  decide +kernel

private theorem case1 : fits ([(0,0),(0,1),(0,2),(1,-1)],[(0,-1),(1,1)]) := by
  decide +kernel

private theorem case2 : fits ([(0,0),(0,1),(1,-1),(1,0)],[(0,-1),(2,-1)]) := by
  decide +kernel

private theorem case3 : fits ([(0,0),(0,1),(1,-1),(1,1)],[(0,-1),(0,2)]) := by
  decide +kernel

private theorem case4 : fits ([(0,0),(0,1),(0,2),(0,3),(1,-1),(1,3)],[(0,-1),(0,4),(1,1)]) := by
  decide +kernel

private theorem case5 : fits ([(0,0),(0,1),(0,2),(1,-1),(1,0),(1,2)],[(0,-1),(0,3),(2,-1)]) := by
  decide +kernel

private theorem case6 : fits ([(0,0),(0,1),(1,-3),(1,-1),(2,-3),(2,-2)],[(-1,1),(2,-4),(2,-1)]) := by
  decide +kernel

theorem all_fit (u : Piece) (h : u ∈ patterns) : fits u := by
  simp only [patterns,Rooms.forms,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6

end Grow.Rooms

end Hex.Honey
