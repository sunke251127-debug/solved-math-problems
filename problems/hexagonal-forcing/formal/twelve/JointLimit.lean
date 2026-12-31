import JointKeys

/-! Two extra labels per order are possible in just two classes. Counting these labels gives a sharp order budget. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {S : Finset ℕ} {x : Signature}

def PositiveOrders (S : Finset ℕ) := ∀ k ∈ S, 1≤k

def collected (S : Finset ℕ) := S.biUnion pairsAt

theorem collect_iff : x ∈ collected S ↔ ∃ i ∈ S, x ∈ pairsAt i :=
  mem_biUnion

theorem all_collected (h : PositiveOrders S) : collected S ⊆ catalogue := by
  intro x u
  obtain ⟨i,b,w⟩ := collect_iff.mp u
  exact catalogue_all (h i b) w

theorem extra_limits (h : PositiveOrders S) :
    (S.image role).biUnion extra ⊆ collected S ∧ collected S ⊆ ceilingSet (S.image role) := by
  constructor
  · intro x t
    obtain ⟨i,w,y⟩ := mem_biUnion.mp t
    obtain ⟨j,b,rfl⟩ := mem_image.mp w
    have m := (role_table _ (sample_bounds (h j b))).1
    rw [sample_role,← sample_eq j] at m
    exact collect_iff.mpr ⟨j,b,m y⟩
  intro x t
  obtain ⟨j,b,u⟩ := collect_iff.mp t
  have m := (role_table _ (sample_bounds (h j b))).2
  rw [sample_role,← sample_eq j] at m
  rcases mem_union.mp (m u) with o|o
  · exact mem_union_left _ o
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_image_of_mem _ b,o⟩)

theorem roles_range (S : Finset ℕ) : S.image role ∈ (range 5).powerset := by
  apply mem_powerset.mpr
  intro i h
  obtain ⟨k,_,rfl⟩ := mem_image.mp h
  exact mem_range.mpr (role_spec k).2.2.2.2

theorem collect_bound (h : PositiveOrders S) : (collected S).card ≤ S.card+19 := by
  exact (card_le_card (extra_limits h).2).trans
    ((cost_bound _ (roles_range S)).1.trans (Nat.add_le_add_right card_image_le _))

theorem collect_eq (h : PositiveOrders S) :
    (collected S).card=S.card+19 ↔
      (S.image role).card=S.card ∧ 2∈S.image role ∧ 3∈S.image role ∧ 4∉S.image role ∧
        spare ⊆ collected S := by
  obtain ⟨m,w⟩ := extra_limits h
  obtain ⟨l,u⟩ := cost_bound _ (roles_range S)
  constructor
  · intro v
    have i : (S.image role).card≤S.card := card_image_le
    have z := card_le_card w
    have f := u.mp (by omega)
    have e := eq_of_subset_of_card_le w (by omega)
    exact ⟨by omega,f.1,f.2.1,f.2.2,by rw [e]; exact subset_union_left⟩
  rintro ⟨v,a,b,c,d⟩
  have y := eq_of_subset_of_card_le w (card_le_card (union_subset d m))
  rw [y,u.mpr ⟨a,b,c⟩,v]

end Ternary

end Hex.Honey
