import GaugeSet
import GaugeFamily

/-! Two admissible omission tables differ precisely on the union of the corresponding panels. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}

theorem same_reserve (p : Shores.Five.Valid x y z) (u : i ∈ indices x z) (h : ℕ) :
    sheet h x y z (omission x y z i)+rings h i=sheet h x y z (reserve x y z) := by
  have e : i ::ₘ omission x y z i=reserve x y z := by
    rw [cons_plus,add_comm]
    exact omission_pool p (mem_Ico.mp u).1 (mem_Ico.mp u).2
  unfold sheet
  rw [← e,outline_cons]
  ac_rfl

theorem omitted_value (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (u : i ∈ indices x z) (m : ℕ) :
    query m (caseTable n x y z i)+
      (query m (Multiset.replicate 6 0) + if m ∈ panel n i then 1 else 0)=
    query m (sheet (cells n) x y z (reserve x y z)) := by
  obtain ⟨a,b⟩ := valid_index p s u
  have r : query m (rings (cells n) i)=query m (Multiset.replicate 6 0) +
      if m ∈ panel n i then 1 else 0 := by
    rw [rings,add_assoc,query_add,← hit_unit a b m]
    rfl
  rw [← same_reserve p u,query_add,r,caseTable]

theorem omitted_support (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (u : i ∈ indices x z) (v : j ∈ indices x z) (h : i≠j) (m : ℕ) :
    query m (caseTable n x y z i)≠query m (caseTable n x y z j) ↔
      m ∈ panel n i ∨ m ∈ panel n j := by
  have a := omitted_value p s u m
  have b := omitted_value p s v m
  have c : m ∈ panel n i → m ∉ panel n j := fun f g =>
    disjoint_left.mp (panel_split p s u v h) f g
  by_cases f : m ∈ panel n i
  · have g := c f
    rw [if_pos f] at a
    rw [if_neg g] at b
    exact iff_of_true (by omega) (.inl f)
  rw [if_neg f] at a
  by_cases g : m ∈ panel n j
  · rw [if_pos g] at b
    exact iff_of_true (by omega) (.inr g)
  rw [if_neg g] at b
  exact iff_of_false (by omega) (fun t => t.elim f g)

theorem omitted_inj (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    Set.InjOn (caseTable n x y z) ↑(indices x z) := by
  intro i l j r e
  by_contra h
  obtain ⟨a,b⟩ := valid_index p s l
  obtain ⟨m,g⟩ := card_pos.mp (show 0<(panel n i).card by rw [panel_count a b];decide)
  exact ((omitted_support p s l r h m).mpr (.inl g)) (congrArg (query m) e)

end Forests
end Hex.Honey
