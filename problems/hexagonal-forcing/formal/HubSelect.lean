import HubShapes

/-! Reject a wing colliding with the remainder of a marked hub.
The two visible cells at this port are deliberately exempted. -/
namespace Hex.Honey
open Finset
namespace Grow

def remainder (s : Seat) := without hubCells (Seat.cap s)

def checkPost (s : Seat) (V : Stock) (L : List Pt) : Mark → Bool
  | .block i j => bump (remainder s) (turned s L) i j
  | .save n => decide (V[n]?=some (turned s L))

def PostTest (s : Seat) (W V : Stock) : Prop :=
  ∀ L ∈ W, Apart (remainder s).toFinset (turned s L).toFinset → turned s L ∈ V

theorem post_of_review {s : Seat} {W V : Stock} {K : List Mark}
    (v : review (checkPost s V) W K=true) : PostTest s W V := by
  intro L x a
  obtain ⟨b,w⟩ := reviewed v x
  cases b with
  | block i j =>
    exact (bumped (i:=i) (j:=j) (X:=remainder s) (Y:=turned s L) w a).elim
  | save n => exact List.mem_of_getElem? (show V[n]?=some (turned s L) from of_decide_eq_true w)

end Grow

namespace World
open Grow
open scoped Classical
variable (D : World) {i j : D.Area} {t : D.Gate} {c : Bool} {F : Chart c}
    {s : Seat}

theorem wing_filtered {S W V : Stock} (h : D.Trim t) (n : D.JoinAt j i t)
    (m : D.clip j=hubCells.toFinset.image F.f) (v : D.Display j t F s)
    (b : D.BranchList i t S) (w : TailList S W) (p : PostTest s W V) :
    ∃ Z ∈ V, D.wing j i t=Z.toFinset.image F.f := by
  obtain ⟨L,r,y⟩ := D.wing_in_frame h n v b w
  have d := D.wing_far n.sep n.near n.parent
  refine ⟨_,p L r (Apart.back F ?_),y⟩
  rw [remainder,without_set,image_sdiff _ _ F.inj,← m,← v.2,← y]
  exact d

end World
end Hex.Honey