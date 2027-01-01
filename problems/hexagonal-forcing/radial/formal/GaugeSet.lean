import GaugeForm

/-! Four disjoint copies in the original, unshifted histogram for every proper size. Distinctness holds throughout the entire range of relevant sizes. -/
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

def panel (n i : ℕ) : Finset ℕ :=
  {2+unitWidth i,2+times i,2+gapWidth (cells n) i,2+high (cells n) i}

def indices (x z : ℕ) := Finset.Ico 1 (x+z)

theorem indices_card (x z : ℕ) : (indices x z).card=x+z-1 := by
  simp [indices]

theorem valid_index (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (u : i ∈ indices x z) : 1≤i ∧ i≤n := by
  have := mem_Ico.mp u
  unfold Shores.Five.Valid at p
  unfold total at s
  omega

theorem panel_parts (u : 1≤i) (v : i≤n) :
    panel n i={35*i-11,35*i+2,cells n+15-35*i,cells n+2-35*i} := by
  unfold panel high gapWidth times unitWidth cells
  congr 1
  · omega
  congr 1
  · omega
  congr 1
  · omega
  congr 1
  omega

theorem panel_count (u : 1≤i) (v : i≤n) : (panel n i).card=4 := by
  rw [panel_parts u v]
  unfold cells
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals simp only [mem_insert,mem_singleton];omega

theorem panel_index (a : 1≤i) (b : i≤n) (c : 1≤j) (d : j≤n)
    (q : m ∈ panel n i) (u : m ∈ panel n j) : i=j := by
  rw [panel_parts a b] at q
  rw [panel_parts c d] at u
  simp only [cells,mem_insert,mem_singleton] at q u
  omega

theorem panel_split (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (u : i ∈ indices x z) (v : j ∈ indices x z) (m : i≠j) :
    Disjoint (panel n i) (panel n j) := by
  obtain ⟨a,b⟩ := valid_index p s u
  obtain ⟨c,d⟩ := valid_index p s v
  exact disjoint_left.mpr fun _ l r => m (panel_index a b c d l r)

theorem hit_unit (a : 1≤i) (b : i≤n) (m : ℕ) :
    query m (binary (cells n) (unitWidth i)+binary (cells n) (times i))=
      if m ∈ panel n i then 1 else 0 := by
  have more (q : ℕ) (M : Multiset ℕ) : insert q M=q ::ₘ M := rfl
  have alone (q : ℕ) : ({q}:Multiset ℕ)=q ::ₘ 0 := rfl
  rw [query_add]
  simp only [query,binary,more,alone,Multiset.map_cons,Multiset.map_zero,
    Multiset.count_cons,Multiset.count_zero,panel,mem_insert,mem_singleton,
    high,gapWidth,unitWidth,times,cells]
  split_ifs <;> omega

end Forests
end Hex.Honey
