import SplitLedger

/-! Certify the grouping of the three widths as well as their aggregate counts. The third width follows from the sum rule even in the presence of a repetition. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World Hex.Frontier
variable {A B : Finset Pt} {k : ℕ} {R : List Ticket} {r s : Ticket} {D : World} {t : D.Gate}
variable {x y z : ℕ}

theorem ticket_records (a : Optimal D.A k) (hk : 3≤k)
    (v : r.Valid D.A) (e : D.room t.val=r.room)
    (w : x+2 ∈ counts r) : x ∈ D.widths t := by
  obtain ⟨b,i,l⟩ := List.mem_map.mp w
  change b.2.length=x+2 at l
  have f : b.1 ∈ spots D.A r.room := by
    rw [v.2.2.2.2.1,List.mem_toFinset]
    exact List.mem_map_of_mem i
  obtain ⟨p,j⟩ := (Good.connected (X:=r.room) (A:=D.A) ⟨k,hk,a⟩ v.winAt).1
  obtain ⟨s,c⟩ := v.2.2.2.2.2 b i
  have u := recorded hk a e j f
  rw [s.full (c j),List.toFinset_card_of_nodup s.1,l,Nat.add_sub_cancel] at u
  exact u

theorem pin_pair {L : Multiset ℕ} {h : ℕ}
    (f : Triple h L) (i : x ∈ L) (j : y ∈ L) (n : x≠y)
    (w : x+y+z=h+h) : L={x,y,z} := by
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem i
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp j).resolve_left n.symm)
  have k := f.size
  rw [Multiset.card_cons,Multiset.card_cons] at k
  obtain ⟨b,rfl⟩ := Multiset.card_eq_one.mp (show V.card=1 by omega)
  have c := f.total
  simp at c
  rw [show b=z by omega]
  rfl

def TrioTest (h : ℕ) (r : Ticket) (x y z : ℕ) :=
  r.room.card=6 ∧ x+2 ∈ counts r ∧ y+2 ∈ counts r ∧ x≠y ∧ x+y+z=h+h

instance (h r x y z) : Decidable (TrioTest h r x y z) := by unfold TrioTest;infer_instance

theorem trio_result (a : Optimal D.A k) (hk : 3≤k)
    (v : r.Valid D.A) (g : TrioTest D.A.card r x y z) :
    ∃ t ∈ D.forks 3, D.room t.val=r.room ∧ D.widths t={x,y,z} := by
  obtain ⟨t,m⟩ := Good.room (D:=D) ⟨k,hk,a⟩ v.winAt
  have e := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1
  rw [m,g.1] at e
  have h := (D.at_fork 3).mpr (show D.numRegion t=3 by omega)
  exact ⟨t,h,m,pin_pair (D.widths_triple hk a h)
    (ticket_records a hk v m g.2.1) (ticket_records a hk v m g.2.2.1) g.2.2.2.1 g.2.2.2.2⟩

end Shores.Delta
end Hex.Honey
