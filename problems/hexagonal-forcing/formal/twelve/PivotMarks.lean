import PivotRecord
import TripleCuts
import Collected9

/-! Carry the exact moment of the central terminal through the four nonempty pivot tables at order nine. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

theorem shape1 : Recognizes 168 Cards9c1p01.family :=
  traces Crown9c1.center Tray9c1p0.board Tray9c1p1.board
    (by decide) Cards9c1p01.valid (by decide +kernel)

theorem shape2 : Recognizes 136 Cards9c2p01.family :=
  traces Crown9c2.center Tray9c2p0.board Tray9c2p1.board
    (by decide) Cards9c2p01.valid (by decide +kernel)

theorem shape3 : Recognizes 94 Cards9c3p01.family :=
  traces Crown9c3.center Tray9c3p0.board Tray9c3p1.board
    (by decide) Cards9c3p01.valid (by decide +kernel)

theorem shape4 : Recognizes 94 Cards9c4p01.family :=
  traces Crown9c4.center Tray9c4p0.board Tray9c4p1.board
    (by decide) Cards9c4p01.valid (by decide +kernel)

theorem shape34 : Recognizes 94 (Cards9c3p01.family++Cards9c4p01.family) :=
  fun _ m => (List.mem_append.mp m).elim (shape3 _) (shape4 _)

theorem extend_count {L : Stock} {u : List ℤ} {z : Buck 6} {n : ℕ}
    (h : PivotBook L 9 u z n) (d : u.Nodup) (v : Recognizes m L)
    (c : ∀ A, Traced m A → Within L A) : CountsClasses (Traced m) n := by
  have y := h.chart.classified d h.size v (fun e a => traced_move e a) c
  have w (l : ℕ) (f : L.length=l) : CountsClasses (Traced m) l := by
    subst l
    exact ⟨_,y.2⟩
  exact w _ y.1

end Grow.Rooms

end Hex.Honey
