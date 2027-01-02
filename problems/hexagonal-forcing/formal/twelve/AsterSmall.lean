import StarSound

/-! A short branch contributes five new cells and exactly one unit to the required lower bound. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
open World Grow

namespace Aster
variable {X : List Pt}

variable {x : Grow.Panel} {L : List Grow.Panel} {j u v : ℕ}

structure Small (x : Grow.Panel) : Prop where
  data : x.facts hubCells postA 5
  limb : WideLimb (portCells postA) x.cells.toFinset (tint postA.2) 1

theorem Small.far (h : Small x) :
    Apart (hubCells.toFinset \ portCells postA) x.cells.toFinset := by
  unfold portCells
  rw [← without_set]
  exact apart_check h.data.2.2.2

theorem Small.free (h : Small x) :
    Disjoint hubCells.toFinset x.cells.toFinset :=
  disjoint_patch h.limb.1.clear h.far

theorem Small.size (h : Small x) : x.cells.toFinset.card=5 :=
  (List.toFinset_card_of_nodup h.data.2.1).trans h.data.2.2.1

def Board (L : List Grow.Panel) :=
  ∀ x ∈ L, WideLimb (portCells postA) x.cells.toFinset (tint postA.2) 1

theorem Board.add (f : Limb basePair.toFinset X.toFinset true 1)
    (g : WitnessSocket basePair.toFinset X.toFinset true) (h : Board L) :
    Board (⟨turned postA X,j,u,v⟩::L) := by
  intro a w
  rcases List.mem_cons.mp w with rfl|w
  · exact wide_turn postA f g
  exact h _ w

end Aster
end Hex.Honey
