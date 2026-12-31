import CoveBack
import BudMask

/-! The private-terminal bound and the size-37 companion characterize row 1. Size 51 alone could come from the ternary terminal of row 13. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

open Books Books.Sections Grow

theorem from_binary_print {u : Piece} (h : PrintAt X u g)
    (d : (u.1.toFinset.image g.map).card=4) :
    BinaryFlag 0 (basePair.toFinset ∪ X) := by
  obtain ⟨v,s,w,b,l⟩ := h
  refine ⟨_,s,d,w,u,v,s.trans (subset_insert _ _),_,g.chart,?_,?_⟩
  · rw [funext g.action]
  rw [funext g.action,b]

theorem BinaryFlag.turn {L : List Pt} (s : Seat)
    (h : BinaryFlag 0 (basePair.toFinset ∪ L.toFinset)) :
    BinaryFlag s.1 ((Seat.cap s).toFinset ∪ (turned s L).toFinset) := by
  have m := h.move s.pose.chart
  have d : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  have e : s.pose.map 0=s.1 := by
    rw [← s.pose.action,s.pose.home_point]
    rfl
  rw [image_union,funext s.pose.action,e,← map_list,← map_list,d] at m
  exact m

theorem Slot.at_pin (r : Slot A S p) (s : S ⊆ A) (d : Apart S T)
    (h : Hooks p S X) (u : Apart (A \ S) X) (v : Apart (A \ T) Y)
    (g : Apart X Y) (l : Meets (S ∪ X)) :
    Side (A ∪ X ∪ Y) p (S ∪ X) := by
  refine ⟨(union_subset_union s (Subset.refl _)).trans subset_union_left,
    mem_union_left _ (mem_union_left _ r.belongs),
    fun z => (mem_union.mp z).elim r.away h.2.1,l,?_,h.1⟩
  intro x m y n a b
  have f : y ∉ S := fun i => b (mem_union_left _ i)
  have t : y ∉ X := fun i => b (mem_union_right _ i)
  rcases mem_union.mp m with i|i <;> rcases mem_union.mp n with j|j
  · exact r.edge _ i _ ((mem_union.mp j).resolve_right t) a f
  · exact False.elim (v _ (mem_sdiff.mpr ⟨s i,disjoint_left.mp d.disj i⟩) _ j (.inr a))
  · exact False.elim (u _ (mem_sdiff.mpr ⟨(mem_union.mp j).resolve_right t,f⟩) _ i (.inr a.symm))
  exact False.elim (g _ i _ j (.inr a))

set_option maxHeartbeats 3000000 in
theorem primary_test : ∀ u ∈ album,
    18 ≤ u.2.2.count 2 → 1 ≤ u.2.2.count 37 →
    u.1=sheet 1 ∧ u.2.2.count 51+u.2.2.count 24=2 := by decide +kernel

theorem primary (a : Optimal A 10) (b : 18≤(read A 2).card)
    (u : Side A p U) (v : BinaryFlag p U) (d : U.card=51) :
    Exhibits A (sheet 1) ∧ (two A 51 24).card≤2 := by
  obtain ⟨M,f⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,f⟩
  obtain ⟨n,y,e⟩ := u.opposite (D:=D) (by decide : 3≤10) a v
  have c : D.A.card=84 := a.2.2.2.trans (by rw [formula]; decide)
  have j : n=37 := by omega
  subst n
  obtain ⟨r,w,g⟩ := exhibit_entry (D:=D) a
  have z (m : ℕ) : r.2.2.count m=(read A m).card :=
    ((exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally w g m)).symm
  have q := primary_test r w
  rw [z,z,z,z] at q
  obtain ⟨s,t⟩ := q b (card_pos.mpr y)
  exact ⟨s ▸ (show Exhibits A r.1 from g),(card_union_le _ _).trans t.le⟩

end Shores

end Hex.Honey
