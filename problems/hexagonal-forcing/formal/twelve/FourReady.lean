import FourStart
import StarAssembly
import StarFinish
import PanelRows
import FrameSound

/-! Four disjoint certified branches give an area minimizer of the prescribed intrinsic class. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Grow
variable {A B S X Y Z : Finset Pt} {b c : Bool} {k l : ℕ}
  {P Q : Patch} {p : Pt} {U W : Finset V} {s t : Seat} {M R : Finset Seat}

namespace Grow
variable {H : List Pt} {a u v w : Panel} {L : List Panel} {j : ℕ}

def StarBoard (s : Seat) (L : List Panel) : Prop :=
  ∀ a ∈ L, WideLimb (portCells s) a.cells.toFinset (tint s.2) 3

theorem StarBoard.add {i j l : ℕ}
    (f : Limb basePair.toFinset H.toFinset true 3)
    (g : WitnessSocket basePair.toFinset H.toFinset true) (h : StarBoard s L) :
    StarBoard s (⟨turned s H,i,j,l⟩::L) := by
  intro a w
  rcases List.mem_cons.mp w with rfl|w
  · exact wide_turn s f g
  exact h _ w

structure StarPanel (s : Seat) (a : Panel) : Prop where
  data : a.facts hubCells s 22
  limb : WideLimb (portCells s) a.cells.toFinset (tint s.2) 3

theorem StarPanel.far (h : StarPanel s a) :
    Apart (hubCells.toFinset \ portCells s) a.cells.toFinset := by
  unfold portCells
  rw [← without_set]
  exact apart_check h.data.2.2.2

theorem StarPanel.free (h : StarPanel s a) :
    Disjoint hubCells.toFinset a.cells.toFinset :=
  disjoint_patch h.limb.1.clear h.far

theorem StarPanel.size (h : StarPanel s a) : a.cells.toFinset.card=22 :=
  (List.toFinset_card_of_nodup h.data.2.1).trans h.data.2.2.1

theorem left_more (f : Apart (A \ S) X) (h : Apart Y X) :
    Apart ((A ∪ Y) \ S) X := by
  apply (f.symm.add h.symm).symm.sub
  intro i w
  obtain ⟨g,n⟩ := mem_sdiff.mp w
  exact mem_union.mpr ((mem_union.mp g).imp_left (fun h => mem_sdiff.mpr ⟨h,n⟩))

end Grow

end Hex.Honey
