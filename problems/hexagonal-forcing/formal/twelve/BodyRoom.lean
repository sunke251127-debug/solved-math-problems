import TailChart
import UnitRoom
import BridgeTable

/-! Normalize a two-area body at its marked socket. The same ten terminal rooms can then be used at every free end. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g : Pose} {s : Seat}

variable {H J X Y : List Pt} {k n m : ℕ} {T : Link} {t u : Seat} {b : Bool}


def BodyCost (X : List Pt) (k : ℕ) :=
  ReadyTail (basePair.toFinset ∪ X.toFinset) basePair.toFinset true k

theorem BodyCost.pose (p : ReadyTail H.toFinset (Seat.cap s).toFinset (tint s.2) k)
    (g : Pose) (w : same (H.map g.map) (basePair++X)=true)
    (v : same ((Seat.cap s).map g.map) basePair=true)
    (c : recolour (!tint g.turn) (tint s.2)=true) : BodyCost X k := by
  have a := p.move g.chart
  rw [funext g.action,← map_list,← map_list,same_iff.mp w,same_iff.mp v,
    List.toFinset_append,c] at a
  exact a

theorem BodyCost.turn (s : Seat) (p : BodyCost X k) :
    ReadyTail ((Seat.cap s).toFinset ∪ (turned s X).toFinset) (Seat.cap s).toFinset (tint s.2) k := by
  have u := ReadyTail.move p s.pose.chart
  rw [funext s.pose.action,image_union,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by simp [recolour,Seat.pose]
  rwa [e,g] at u

structure SoundRoom (T : Link) : Prop where
  disk : SingleBlock T.room.toFinset
  hue : tint T.side.2=true
  base : ∀ p ∈ basePair, p ∈ T.room
  other : ∀ p ∈ Seat.cap T.side, p ∈ T.room
  clear : T.side.1 ∉ T.room
  behind : ∀ p ∈ T.room, p ∉ Seat.cap T.side → ¬Adj p T.side.1

def FitsRoom (T : Link) (X : List Pt) :=
  Apart ((turned T.side X).toFinset \ {T.side.1}) (0::T.room).toFinset

theorem BodyCost.finish (p : BodyCost X k) (c : SoundRoom T) (u : FitsRoom T X) :
    BranchCredit basePair.toFinset (addon T X).toFinset true k := by
  have d := p.turn T.side
  rw [c.hue] at d
  rw [addon,List.toFinset_append,without_set]
  have a : basePair.toFinset ⊆ T.room.toFinset := fun _ h =>
    List.mem_toFinset.mpr (c.base _ (List.mem_toFinset.mp h))
  have r : ∀ y ∈ (turned T.side X).toFinset, ∀ x ∈ T.room.toFinset,
      y=T.side.1 ∨ ¬(x=y ∨ Adj x y) := by
    intro y h x l
    by_cases f : y=T.side.1
    · exact .inl f
    refine .inr fun t => u y (mem_sdiff.mpr ⟨h,fun k => f (mem_singleton.mp k)⟩)
      x (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp l))) ?_
    exact t.imp Eq.symm Adj.symm
  apply d.through c.disk (fun _ h => List.mem_toFinset.mpr (c.other _ (List.mem_toFinset.mp h))) a
  · intro x h y l v
    obtain ⟨i,j⟩ := mem_sdiff.mp h
    rcases r _ l _ i with e|e
    · subst y
      have f := List.mem_toFinset.mp i
      exact v.elim (fun b => c.clear (b ▸ f))
        (c.behind _ f (fun w => j (List.mem_toFinset.mpr w)))
    exact e v
  exact disjoint_left.mpr fun y h l => (r _ l _ (a h)).elim
    (fun e => c.clear (e ▸ List.mem_toFinset.mp (a h))) (fun f => f (.inl rfl))

end Hex.Honey.Grow
