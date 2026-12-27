import BoardCaps
import HubShapes

/-! Joining disjoint ranges of a panel list needs no further geometry. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ} {S T Z : Stock} {v : List ℤ}

theorem Board.append (p : Board H s b n L) (q : Board H s b n R) :
    Board H s b n (L++R) :=
  ⟨fun x m => (List.mem_append.mp m).elim (p.basic x) (q.basic x),
   fun x m => (List.mem_append.mp m).elim (p.fit x) (q.fit x)⟩

theorem BoardCaps.append (p : BoardCaps s b L) (q : BoardCaps s b R) :
    BoardCaps s b (L++R) :=
  fun x m => (List.mem_append.mp m).elim (p x) (q x)

theorem JoinsAt.pair {P Q : Stock} (l : JoinsAt S hubCells postA postB P Q)
    (r : JoinsAt T hubCells postA postC P Q)
    (p : Seat) (h : p=postB ∨ p=postC) :
    JoinsAt (S++T) hubCells postA p P Q := by
  rcases h with rfl|rfl
  · exact l.mono fun _ x => List.mem_append_left _ x
  exact r.mono fun _ x => List.mem_append_right _ x

end Hex.Honey.Grow
