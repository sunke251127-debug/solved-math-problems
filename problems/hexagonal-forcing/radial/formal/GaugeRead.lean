import GaugeSet

/-! On every panel, the variable part of a raw bin is exactly a nonroot multiplicity. Two unequal remainders of the same mass differ in at least two places. -/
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

theorem local_four (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (t : ∀ j ∈ R, 1≤j ∧ j<x+z) (u : i ∈ indices x z) (l : m ∈ panel n i) :
    query m (Fours (cells n) R)=R.count i := by
  induction R using Multiset.induction_on with
  | empty => simp [Fours,query]
  | @cons j R ih =>
    have b : j ∈ indices x z := mem_Ico.mpr (t _ (Multiset.mem_cons_self _ _))
    obtain ⟨A,B⟩ := valid_index p s b
    rw [fours_at,query_add,hit_unit A B,ih (fun k e => t k (Multiset.mem_cons_of_mem e)),
      Multiset.count_cons]
    by_cases h : i=j
    · subst j
      simp [l,add_comm]
    have q : m ∉ panel n j := fun r => disjoint_left.mp (panel_split p s u b h) l r
    rw [if_neg q]
    split <;> omega

theorem local_read (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (a : ∀ j ∈ R, 1≤j ∧ j<x+z) (b : ∀ j ∈ S, 1≤j ∧ j<x+z)
    (e : R.card=S.card) (u : i ∈ indices x z) (l : m ∈ panel n i) :
    query m (sheet (cells n) x y z R)=query m (sheet (cells n) x y z S) ↔
    R.count i=S.count i := by
  simp only [sheet,outline_equal,query_add,local_four p s a u l,local_four p s b u l,e]
  omega

theorem strict_bin (e : R.card=S.card) (f : R≠S) :
    ∃ i ∈ R, S.count i<R.count i := by
  by_contra! t
  apply f
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr ?_) e.ge
  intro i
  by_cases h : i ∈ R
  · exact t i h
  rw [Multiset.count_eq_zero.mpr h]
  exact Nat.zero_le _

end Forests
end Hex.Honey
