import HarborQuick

/-! A bit-indexed spanning order certifies a component without repeated pairwise adjacency tests. -/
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

def onward (x : Pt) (L : List Pt) :=
  (mask L).testBit (code x)=false ∧
  (L.isEmpty=true ∨ ∃ y ∈ nbr x, fits y ∧ (mask L).testBit (code y)=true)

instance (x L) : Decidable (onward x L) := by unfold onward;infer_instance

def traceOrder : List Pt → Bool
  | [] => true
  | x::L => decide (onward x L) && traceOrder L

theorem traced {L : List Pt} (v : FitsAll L) (s : traceOrder L=true) :
    L.Nodup ∧ peels L=true := by
  induction L with
  | nil => exact ⟨List.nodup_nil,rfl⟩
  | cons x L ih =>
    obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp s
    have h : FitsAll L := fun y n => v y (List.mem_cons_of_mem x n)
    obtain ⟨d,g⟩ := ih h w
    obtain ⟨q,b⟩ := of_decide_eq_true u
    refine ⟨List.nodup_cons.mpr ⟨?_,d⟩,Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr ?_,g⟩⟩
    · intro e
      have z := (lookup h (v x List.mem_cons_self)).mpr e
      simp only [q] at z
      contradiction
    rcases b with j|⟨y,n,f,m⟩
    · exact .inl j
    exact .inr (List.any_eq_true.mpr ⟨y,(lookup h f).mp m,decide_eq_true (mem_nbr.mp n)⟩)

def PathTest (n : ℕ) (x : Pt) (U : List Pt) :=
  FitsAll U ∧ traceOrder U=true ∧
  (∀ y ∈ U, y≠x ∧ n.testBit (code y)=true) ∧
  ∀ y ∈ U, ∀ i : I, let z := y+dir i; z≠x → n.testBit (code z)=true → (mask U).testBit (code z)=true

instance (n x U) : Decidable (PathTest n x U) := by unfold PathTest;infer_instance

theorem PathTest.pass {n : ℕ} {U : List Pt} (z : PathTest n x U) : Checked n x U :=
  let v := traced z.1 z.2.1
  ⟨v.1,v.2,z.1,z.2.2⟩

def Ticket.Quick (A : Finset Pt) (n : ℕ) (r : Ticket) :=
  r.tile ∈ patterns ∧ r.room ⊆ A ∧ spots A r.room=r.tile.2.toFinset.image r.pose.map ∧
  r.pins.Nodup ∧ spots A r.room=r.pins.toFinset ∧
  ∀ b ∈ r.blocks, PathTest n b.1 b.2 ∧ ∀ x ∈ r.room, x ∈ b.2

instance (A n r) : Decidable (Ticket.Quick A n r) := by unfold Ticket.Quick;infer_instance

theorem quick_test {L : List Pt} {n : ℕ} {R : List Ticket} (h : Indexed L n)
    (v : ∀ r ∈ R, r.Quick L.toFinset n) : ∀ r ∈ R, r.Valid L.toFinset := by
  apply indexed_check h
  intro r m
  obtain ⟨a,b,c,d,e,f⟩ := v r m
  exact ⟨a,b,c,d,e,fun t i => ⟨(f _ i).1.pass,fun _ j =>
    List.mem_toFinset.mpr ((f _ i).2 _ j)⟩⟩

end Harbors

end Hex.Honey
