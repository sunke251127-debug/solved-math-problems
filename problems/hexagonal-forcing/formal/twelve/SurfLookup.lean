import SurfFast

/-! Compute a room boundary using its own halo, so that the complete drawing does not have to be normalized for each contact. -/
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

def present (n : ℕ) (x : Pt) := fits x ∧ n.testBit (code x)=true
instance (n x) : Decidable (present n x) := by unfold present;infer_instance

def ringIn (n : ℕ) (U : Finset Pt) := (halo U).filter (present n)

theorem at_index {L : List Pt} {n : ℕ} (h : Indexed L n) :
    present n x ↔ x ∈ L.toFinset := by
  rw [present,← h.2,List.mem_toFinset]
  exact ⟨fun u => (lookup h.1 u.1).mp u.2,fun t =>
    ⟨h.1 _ t,(lookup h.1 (h.1 _ t)).mpr t⟩⟩

theorem ring_eq {L : List Pt} {n : ℕ} (h : Indexed L n) (U : Finset Pt) :
    ringIn n U=spots L.toFinset U := by
  ext x
  rw [ringIn,mem_filter,at_index h,spots,mem_inter,and_comm]

def Ticket.ReadyAt (n : ℕ) (r : Ticket) :=
  r.tile ∈ patterns ∧ (∀ x ∈ r.room, present n x) ∧
  ringIn n r.room=r.tile.2.toFinset.image r.pose.map ∧
  r.pins.Nodup ∧ ringIn n r.room=r.pins.toFinset ∧
  ∀ b ∈ r.blocks, PathTest n b.1 b.2 ∧ ∀ x ∈ r.room, x ∈ b.2

instance (n r) : Decidable (Ticket.ReadyAt n r) := by unfold Ticket.ReadyAt;infer_instance

theorem test_mask {L : List Pt} {n : ℕ} {R : List Ticket} (h : Indexed L n)
    (v : ∀ r ∈ R, r.ReadyAt n) : ∀ r ∈ R, r.Valid L.toFinset := by
  apply quick_test h
  intro r i
  obtain ⟨a,b,c,d,e,f⟩ := v r i
  rw [ring_eq h] at c e
  exact ⟨a,fun x m => (at_index h).mp (b x m),c,d,e,f⟩

end Harbors

end Hex.Honey
