import GroveDifference

/-! A parent is one larger than the sum of its positive children. This incidence equation retains multiplicities. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

theorem mem_child {C : Multiset ℕ} (v : j ∈ C) : j<node C := by
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem v
  rw [node,Multiset.sum_cons]
  omega

theorem mem_row (m : j ∈ K.sum) : ∃ C ∈ K, j ∈ C := by
  induction K using Multiset.induction_on with
  | empty => simp at m
  | @cons C K ih =>
    rw [Multiset.sum_cons,Multiset.mem_add] at m
    rcases m with v|v
    · exact ⟨C,Multiset.mem_cons_self _ _,v⟩
    obtain ⟨E,e,f⟩ := ih v
    exact ⟨E,Multiset.mem_cons_of_mem e,f⟩

theorem below_parent (m : j ∈ children K) :
    0<j ∧ ∃ a ∈ K.map node, j<a := by
  obtain ⟨v,w⟩ := Multiset.mem_filter.mp m
  obtain ⟨C,h,r⟩ := mem_row v
  exact ⟨Nat.pos_of_ne_zero w,node C,Multiset.mem_map.mpr ⟨C,h,rfl⟩,mem_child r⟩

theorem Reading.inventory (p : Reading n x y z T U K) :
    U=roots x y z+children K := by
  have r := band_steps p.range_ok
  ext j
  by_cases l : 1≤j ∧ j≤n
  · exact p.parents l
  rw [outside_count r.1 l,Multiset.count_add]
  have s : ∀ i ∈ roots x y z, 1≤i ∧ i≤n := by
    obtain ⟨a,b,c,d⟩ := p.params
    intro i e
    simp only [roots,extras,Multiset.mem_cons,Multiset.notMem_zero,or_false] at e
    omega
  have t : ∀ i ∈ children K, 1≤i ∧ i≤n := by
    intro i e
    obtain ⟨b,j,m,u⟩ := below_parent e
    have := r.2 _ m
    omega
  rw [outside_count s l,outside_count t l,add_zero]

structure Stock (R U : Multiset ℕ) (K : Rows) : Prop where
  nodes : K.map node=U
  inventory : U=R+children K

theorem Reading.stock (p : Reading n x y z T U K) : Stock (roots x y z) U K :=
  ⟨p.same,p.inventory⟩

end Forests
end Hex.Honey
