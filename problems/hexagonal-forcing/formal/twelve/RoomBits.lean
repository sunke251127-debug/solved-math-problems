import ProofBody12
import CleanMask

/-! Join an oriented body to its four-cell room with a single mask test. This exclusion uses only positivity of bits, so it needs no coordinate bounds. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}

variable {H J X Y : List Pt} {k n m : ℕ} {T : Link} {t u : Seat} {b : Bool}


open Saddle

theorem disjoint_by_bits (u : (paint X &&& paint (Y.flatMap stencil))=0) :
    ∀ a ∈ X, ∀ b ∈ Y, ¬(a=b ∨ Adj a b) :=
  mask_space (x:=⟨Y,0,paint Y,paint (Y.flatMap stencil)⟩) u (paint_ok rfl rfl)

theorem BodyCost.install (p : BodyCost X k) (c : SoundRoom T)
    (e : Y=addon T X)
    (h : (paint (without (turned T.side X) [T.side.1]) &&&
          paint ((0::T.room).flatMap stencil))=0) :
    BranchCredit basePair.toFinset Y.toFinset true k := by
  rw [e]
  exact p.finish c (fits_room_check (disjoint_by_bits h))

end Hex.Honey.Grow
