import HarborSeam
import SidePair12

/-! Local certificates for one placement and all its directed components. An explicit flood is accepted only if every boundary edge is accounted for. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

open Frontier Grow

abbrev Cut := Pt × List Pt
abbrev Tag := ℕ × Bool

def Closed (A : Finset Pt) (U : List Pt) :=
  U.Nodup ∧ peels U=true ∧ (∀ x ∈ U, x ∈ A) ∧
    ∀ x ∈ U, ∀ y ∈ nbr x, y ∈ A → y ∈ U

instance decClosed (A U) : Decidable (Closed A U) := by unfold Closed;infer_instance

theorem Closed.full {L : List Pt} (v : Closed A L) (i : x ∈ L.toFinset) :
    component A x=L.toFinset := by
  obtain ⟨_,h,s,g⟩ := v
  apply flood i (fun y m => s y (List.mem_toFinset.mp m)) (peels_linked h)
  exact fun y m z n d => List.mem_toFinset.mpr (g y (List.mem_toFinset.mp m) z (mem_nbr.mpr d) n)

structure Ticket where
  tile : Piece
  pose : Pose
  blocks : List Cut

namespace Ticket
variable {r : Ticket} {b : Cut}

def room (r : Ticket) := r.tile.1.toFinset.image r.pose.map
def pins (r : Ticket) := r.blocks.map Prod.fst

def Valid (A : Finset Pt) (r : Ticket) :=
  r.tile ∈ patterns ∧ r.room ⊆ A ∧ spots A r.room=r.tile.2.toFinset.image r.pose.map ∧
  r.pins.Nodup ∧ spots A r.room=r.pins.toFinset ∧
  ∀ b ∈ r.blocks, Closed (A.erase b.1) b.2 ∧ r.room ⊆ b.2.toFinset

instance decValid (A r) : Decidable (Valid A r) := by unfold Valid;infer_instance

theorem Valid.winAt (v : r.Valid A) : r.room ∈ windows A := by
  refine win.mpr ⟨r.tile,v.1,v.2.1,_,r.pose.chart,?_,?_⟩
  · rw [funext r.pose.action];rfl
  rw [funext r.pose.action]
  exact v.2.2.1

def tag (b : Cut) : Tag := (b.2.length,decide ((0 : Pt) ∈ b.2))

theorem Valid.read (v : r.Valid A) (a : Good A) (t : b ∈ r.blocks) :
    ((basin A r.room b.1).card,decide ((0 : Pt) ∈ basin A r.room b.1))=tag b := by
  obtain ⟨x,m⟩ := (a.connected v.winAt).1
  obtain ⟨u,z⟩ := v.2.2.2.2.2 b t
  have h : b.1 ∈ spots A r.room := by
    rw [v.2.2.2.2.1,List.mem_toFinset]
    exact List.mem_map_of_mem t
  rw [a.basin v.winAt h m,u.full (z m),List.toFinset_card_of_nodup u.1]
  simp [tag]

def tags (r : Ticket) : List Tag := if (0 : Pt) ∈ r.room then [] else r.blocks.map tag
end Ticket

end Harbors

end Hex.Honey
