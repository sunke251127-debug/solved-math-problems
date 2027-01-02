import HarborTicket

/-! A list with exactly 28 distinct, recognized rooms covers every terminal of an order-fourteen optimum. Equality of its rooted records is tested as a multiset. -/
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

def evaluate (f : Test) (L : List Tag) := (L.map fun t => f t.1 t.2).sum

theorem Ticket.Valid.compute {r : Ticket} (a : Good A) (v : r.Valid A) (f : Test) :
    (if (0 : Pt) ∉ r.room then score A r.room 0 f else 0)=evaluate f r.tags := by
  by_cases e : (0 : Pt) ∈ r.room
  · simp [e,Ticket.tags,evaluate]
  rw [if_pos e,score,v.2.2.2.2.1,List.sum_toFinset _ v.2.2.2.1]
  unfold Ticket.tags
  rw [if_neg e,evaluate,Ticket.pins,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b m
  exact congrArg (fun x : Tag => f x.1 x.2) (v.read a m)

variable {R : List Ticket}

def Complete (A : Finset Pt) (R : List Ticket) :=
  (R.map Ticket.room).Nodup ∧ R.length=28 ∧ ∀ r ∈ R, r.Valid A

theorem Complete.exact (a : Optimal A 14) (v : Complete A R) :
    (R.map Ticket.room).toFinset=windows A := by
  apply eq_of_subset_of_card_le
  · intro X e
    obtain ⟨r,b,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
    exact (v.2.2 r b).winAt
  rw [List.toFinset_card_of_nodup v.1,List.length_map,v.2.1,window_count (by decide) a]

theorem sweep (f : Test) (R : List Ticket) :
    evaluate f (R.flatMap Ticket.tags)=(R.map (fun r => evaluate f r.tags)).sum := by
  induction R with
  | nil => rfl
  | cons h t ih =>
    unfold evaluate at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem Complete.entry_eq (a : Optimal A 14) (v : Complete A R) (f : Test) :
    entry A 0 f=evaluate f (R.flatMap Ticket.tags) := by
  rw [entry,away,sum_filter,← v.exact a,List.sum_toFinset _ v.1,List.map_map,sweep]
  apply congrArg List.sum
  exact List.map_congr_left (fun r h => (v.2.2 r h).compute ⟨14,by decide,a⟩ f)

theorem Complete.entries {S : List Ticket} {b : List Tag}
    (a : Optimal A 14) (v : Complete A R)
    (c : Optimal B 14) (w : Complete B S)
    (h : (R.flatMap Ticket.tags).Perm b) (j : (S.flatMap Ticket.tags).Perm b) (f : Test) :
    entry A 0 f=entry B 0 f := by
  rw [v.entry_eq a,w.entry_eq c,evaluate,evaluate]
  exact ((h.trans j.symm).map _).sum_eq

end Harbors

end Hex.Honey
