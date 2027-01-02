import HarborBits

/-! Each drawing supplies a shared bit mask. The compressed lookup certificate implies the same ordinary finite-set predicates as the small cases. -/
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

def Indexed (L : List Pt) (n : ℕ) := FitsAll L ∧ mask L=n
instance indexedDec (L n) : Decidable (Indexed L n) := by unfold Indexed; infer_instance

def Ticket.Fast (A : Finset Pt) (n : ℕ) (r : Ticket) :=
  r.tile ∈ patterns ∧ r.room ⊆ A ∧ spots A r.room=r.tile.2.toFinset.image r.pose.map ∧
  r.pins.Nodup ∧ spots A r.room=r.pins.toFinset ∧
  ∀ b ∈ r.blocks, Checked n b.1 b.2 ∧ r.room ⊆ b.2.toFinset

instance fastDec (A n r) : Decidable (Ticket.Fast A n r) := by unfold Ticket.Fast;infer_instance

theorem indexed_check {L : List Pt} {n : ℕ} {R : List Ticket} (h : Indexed L n)
    (v : ∀ r ∈ R, r.Fast L.toFinset n) : ∀ r ∈ R, r.Valid L.toFinset := by
  intro r m
  obtain ⟨a,b,c,d,e,f⟩ := v r m
  exact ⟨a,b,c,d,e,fun x i => ⟨Closed.of_bits h.1 h.2 (f _ i).1,(f _ i).2⟩⟩

end Harbors

end Hex.Honey
