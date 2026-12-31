import SurfSplit
import HarborPlain

/-! Convert a full list of recognized windows to a certified rooted record and two shared-degree statistics. -/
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

variable {Z : List Ticket} {W : List (List Pt)}

structure FullMap (A : Finset Pt) (k : ℕ) (Z : List Ticket) : Prop where
  low : 3≤k
  opt : Optimal A k
  unique : (Z.map Ticket.room).Nodup
  length : Z.length=2*k
  checked : ∀ r ∈ Z, r.Valid A

def drawn (Z : List Ticket) := (Z.map Ticket.room).toFinset

def quiet (Z : List Ticket) := (drawn Z).filter (fun U => (0 : Pt) ∉ U)

theorem FullMap.exact (b : FullMap A k Z) : drawn Z=windows A := by
  unfold drawn
  apply eq_of_subset_of_card_le
  · intro X e
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
    exact (b.checked r t).winAt
  rw [List.toFinset_card_of_nodup b.unique,List.length_map,b.length,window_count b.low b.opt]

theorem FullMap.entry (b : FullMap A k Z) (f : Test) :
    Harbors.entry A 0 f=evaluate f (Z.flatMap Ticket.tags) := by
  rw [Harbors.entry,away,sum_filter,← b.exact,drawn,List.sum_toFinset _ b.unique,
    List.map_map,sweep]
  apply congrArg List.sum
  exact List.map_congr_left (fun r h => (b.checked r h).compute ⟨k,b.low,b.opt⟩ f)

theorem FullMap.rest (b : FullMap A k Z) : ground A=restOf A Z := by
  rw [restOf,← show drawn Z=(Z.map Ticket.room).toFinset from rfl,b.exact]
  ext p
  simp only [ground,mem_filter,mem_sdiff,mem_biUnion,id_eq,← win]
  exact and_congr_right (fun _ => not_congr (exists_congr fun _ => and_comm))

def lightSum (W : List (List Pt)) (H : Finset (Finset Pt)) :=
  (W.map fun C => C.length * bright C.toFinset H).sum

theorem measure_light (U : Finset Pt) (H : Finset (Finset Pt)) (h : ∀ C ∈ W, Closed U C) :
    (W.flatten.map (fun p => bright (component U p) H)).sum=lightSum W H := by
  induction W with
  | nil => rfl
  | cons C W ih =>
    have v := h C List.mem_cons_self
    rw [List.flatten_cons,List.map_append,List.sum_append,ih
      (fun X m => h _ (List.mem_cons_of_mem _ m)),lightSum,lightSum,List.map_cons,List.sum_cons]
    congr 1
    calc
      _ = ∑ _ ∈ C.toFinset, bright C.toFinset H := by
        rw [List.sum_toFinset _ v.1]
        apply congrArg List.sum
        apply List.map_congr_left
        intro x m
        rw [v.full (List.mem_toFinset.mpr m)]
      _ = _ := by rw [sum_const,smul_eq_mul,List.toFinset_card_of_nodup v.1]

theorem FullMap.lights (b : FullMap A k Z)
    (e : restOf A Z=W.flatten.toFinset) (j : W.flatten.Nodup)
    (h : ∀ C ∈ W, Closed W.flatten.toFinset C) :
    beacon A=lightSum W (drawn Z) ∧ muted A 0=lightSum W (quiet Z) := by
  have f (F : Finset (Finset Pt)) : lit (ground A) F=lightSum W F := by
    rw [lit,b.rest,e,List.sum_toFinset _ j]
    exact measure_light _ _ h
  rw [beacon,muted,quiet,b.exact]
  exact ⟨f _,f _⟩

end Harbors

end Hex.Honey
