import RoomSpots

/-! Seven local patterns with their complete lists of occupied neighbours. Only the domino and rhombus need an additional orientation fixing the terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

abbrev Piece := List Pt × List Pt

def patterns : List Piece :=
  Rooms.forms.zip [
    [(1,0)],
    [(0,-1),(1,1)],
    [(0,-1),(2,-1)],
    [(0,-1),(0,2)],
    [(0,-1),(0,4),(1,1)],
    [(0,-1),(0,3),(2,-1)],
    [(-1,1),(2,-4),(2,-1)]]

def turns : List Pose := [⟨(0,0),0,false⟩,⟨(0,1),3,false⟩,⟨(0,0),5,true⟩]

def coversSpots (X P : Finset Pt) (c : Bool) :=
  let Y := admitted X c
  2*Y.card≤X.card ∧ (2*Y.card=X.card → spaced Y →
    ∃ g ∈ turns, X=X.image g.map ∧ Y=P.image g.map)

instance covDec (X P : Finset Pt) (c : Bool) : Decidable (coversSpots X P c) := by
  unfold coversSpots
  dsimp only
  infer_instance

def labelOK (u : Piece) := ∀ c : Bool, coversSpots u.1.toFinset u.2.toFinset c

instance labelDec (u : Piece) : Decidable (labelOK u) := by
  unfold labelOK
  infer_instance

theorem names : patterns.map Prod.fst=Rooms.forms := by decide +kernel

theorem no_double : (patterns.map (fun u => mark2 u.1)).Nodup := by
  have e : patterns.map (fun u => mark2 u.1)=(patterns.map Prod.fst).map mark2 := by
    rw [List.map_map];rfl
  rw [e,names]
  exact no_repeats

set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

theorem spots_table : ∀ u ∈ patterns, labelOK u := by decide +kernel

end Grow.Rooms

end Hex.Honey
