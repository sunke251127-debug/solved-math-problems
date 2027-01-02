import HarborBook

/-! A second cover certifies every ordinary region, including its isolation after all recognized windows have been removed. -/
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

variable {R : List Ticket} {W : List (List Pt)}

def restOf (A : Finset Pt) (R : List Ticket) :=
  A \ ((R.map Ticket.room).toFinset.biUnion id)

theorem Complete.rest (a : Optimal A 14) (v : Complete A R) : ground A=restOf A R := by
  rw [restOf,v.exact a]
  ext p
  simp only [ground,mem_filter,mem_sdiff,mem_biUnion,id_eq,← win]
  exact and_congr_right (fun _ => not_congr (exists_congr fun _ => and_comm))

theorem measure_regions (U : Finset Pt) (k : ∀ L ∈ W, Closed U L) :
    (W.flatten.map (fun p => if (component U p).card=5 then 1 else 0 : Pt → ℕ)).sum=
      (W.map fun L => value L.length).sum := by
  induction W with
  | nil => rfl
  | cons L W ih =>
    have v := k L List.mem_cons_self
    rw [List.flatten_cons,List.map_append,List.sum_append,ih
      (fun X m => k _ (List.mem_cons_of_mem _ m)),List.map_cons,List.sum_cons]
    congr 1
    calc
      _ = ∑ _ ∈ L.toFinset, (if L.length=5 then 1 else 0 : ℕ) := by
        rw [List.sum_toFinset _ v.1]
        apply congrArg List.sum
        apply List.map_congr_left
        intro x m
        rw [v.full (List.mem_toFinset.mpr m),List.toFinset_card_of_nodup v.1]
      _ = _ := by
        by_cases e : L.length=5 <;> simp [e,value,List.toFinset_card_of_nodup v.1]

theorem small_check (e : U=W.flatten.toFinset) (j : W.flatten.Nodup)
    (h : ∀ L ∈ W, Closed U L) : small U=(W.map fun L => value L.length).sum := by
  unfold small
  conv => lhs;arg 1;rw [e]
  rw [List.sum_toFinset _ j]
  exact measure_regions U h

theorem Complete.counter (a : Optimal A 14) (v : Complete A R)
    (e : restOf A R=W.flatten.toFinset) (j : W.flatten.Nodup)
    (h : ∀ L ∈ W, Closed W.flatten.toFinset L) :
    Harbors.counter A=(W.map fun L => value L.length).sum := by
  rw [Harbors.counter,v.rest a,e]
  exact small_check rfl j h

end Harbors

end Hex.Honey
