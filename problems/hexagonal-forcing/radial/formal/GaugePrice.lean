import GaugeRecover

/-! The least two masses pay the required distance. Every other panel pays at least its upper half. -/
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
open Channel
variable {P J L : Finset ℕ} {q : ℕ → ℕ} {r t : ℕ}
variable {f g : ℕ → ℕ}
def upperHalf (d : ℕ) := (d+1)/2

def price (b d : ℕ) := d+(b-2)*upperHalf d

theorem enough (p : Shores.Five.Valid x y z) : 2≤(indices x z).card := by
  rw [indices_card]
  unfold Shores.Five.Valid at p
  omega

theorem paid (p : Shores.Five.Valid x y z) (s : n=total x y z) (P : Finset ℕ) (q : ℕ → ℕ) :
    ∑ i ∈ indices x z, mass P q n i ≤ P.card := by
  have a : (↑(indices x z) : Set ℕ).PairwiseDisjoint (picks P q n) :=
    fun _ u _ v h => cheap_pair p s u v h P q
  unfold mass
  rw [← card_biUnion a]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

theorem middle_cost (h : Coverage J f d) (b : 2≤J.card) :
    ∃ i ∈ J, ∃ j ∈ J.erase i, (∀ k ∈ J, f i≤f k) ∧
      (∀ k ∈ J.erase i, upperHalf d≤f k) ∧
      d≤f i+f j ∧
      ((J.card-2)*upperHalf d≤∑ k ∈ (J.erase i).erase j, f k) ∧
      (∑ k ∈ J, f k)=(∑ k ∈ (J.erase i).erase j, f k) + (f i+f j) := by
  obtain ⟨i,u,m⟩ := exists_min_image J f (card_pos.mp (by omega))
  have c := card_erase_of_mem u
  obtain ⟨j,v⟩ := card_pos.mp (show 0<(J.erase i).card by omega)
  have g (k) (t : k ∈ J.erase i) : upperHalf d≤f k := by
    obtain ⟨e,r⟩ := mem_erase.mp t
    have := h k r i u e
    have := m k r
    unfold upperHalf
    omega
  refine ⟨i,u,j,v,m,g,h i u j (mem_erase.mp v).2 (Ne.symm (mem_erase.mp v).1),?_,?_⟩
  · have w : ((J.erase i).erase j).card=J.card-2 := by rw [card_erase_of_mem v,c];omega
    calc
      _ = ∑ _k ∈ (J.erase i).erase j, upperHalf d := by rw [sum_const,smul_eq_mul,w]
      _ ≤ _ := sum_le_sum fun k l => g k (mem_erase.mp l).2
  rw [← sum_erase_add _ f u,← sum_erase_add _ f v]
  omega

theorem minimum_weight (h : Coverage J f d) (b : 2≤J.card) :
    price J.card d≤∑ i ∈ J, f i := by
  obtain ⟨_,_,_,_,_,_,l,r,w⟩ := middle_cost h b
  unfold price
  omega

theorem protect_cost (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (a : Protect n x y z P q r e) :
    price (x+z-1) (r+2*e+1) ≤ P.card := by
  rw [← indices_card]
  exact (minimum_weight ((gauge_test p s).mp a) (enough p)).trans (paid p s P q)

end Forests
end Hex.Honey
