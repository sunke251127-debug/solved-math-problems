import PanelRows
import SpurFit

/-! Join independent portions of a coverage proof. No disjointness is needed for coverage. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow

variable {G H X Y : Stock} {L M : List Panel} {A : List Pt} {s : Seat}

theorem TailList.pair (a : TailList G X) (b : TailList H Y) :
    TailList (G++H) (X++Y) := by
  intro v h C m q
  rcases List.mem_append.mp m with i|j
  · exact List.mem_append_left _ (a v h C i q)
  exact List.mem_append_right _ (b v h C j q)

theorem Accepts.pair (a : Accepts A s X L) (b : Accepts A s Y M) :
    Accepts A s (X++Y) (L++M) := by
  intro C m q
  rcases List.mem_append.mp m with i|j
  · obtain ⟨x,h,e⟩ := a _ i q
    exact ⟨x,List.mem_append_left _ h,e⟩
  obtain ⟨x,h,e⟩ := b _ j q
  exact ⟨x,List.mem_append_right _ h,e⟩

theorem SpurList.pair (a : SpurList G X s) (b : SpurList G Y s) :
    SpurList G (X++Y) s := by
  intro C m q
  exact (List.mem_append.mp m).elim (fun v => a _ v q) (fun v => b _ v q)

end Grow
end Hex.Honey
