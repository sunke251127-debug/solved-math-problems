import GroveInventory

/-! The vertex total, number of positive child slots and total number of empty slots follow from two additive identities. -/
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

theorem sum_clean (M : Multiset ℕ) : (M.filter fun j => j≠0).sum=M.sum := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | @cons a M ih =>
    by_cases p : a=0 <;> simp [p,ih]

theorem sum_nodes (K : Rows) : (K.map node).sum=K.sum.sum+K.card := by
  induction K using Multiset.induction_on with
  | empty => simp
  | @cons C K ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_add,
        ih,Multiset.card_cons,node]
    omega

theorem card_rows (K : Rows) (p : ∀ C ∈ K, C.card=5) : K.sum.card=5*K.card := by
  induction K using Multiset.induction_on with
  | empty => simp
  | @cons C K ih =>
    rw [Multiset.sum_cons,Multiset.card_add,p _ (Multiset.mem_cons_self _ _),
      ih (fun _ h => p _ (Multiset.mem_cons_of_mem h)),Multiset.card_cons]
    omega

theorem Stock.size (p : Stock M U K) : K.card=M.sum := by
  have h := congrArg Multiset.sum (p.nodes.trans p.inventory)
  rw [sum_nodes,Multiset.sum_add,children,sum_clean] at h
  omega

theorem Reading.number (p : Reading n x y z T U K) : K.card=n := by
  rw [p.stock.size,p.order]
  simp only [roots,extras,Multiset.sum_cons,Multiset.sum_zero,total]
  omega

theorem Reading.vertices (p : Reading n x y z T U K) : U.card=n := by
  rw [← p.same,Multiset.card_map,p.number]

theorem Reading.spaces (p : Reading n x y z T U K) :
    (slots x y z U K).card=7*n+4 := by
  have h := card_rows K (fun i v => (p.range_ok.2 _ v).1)
  simp only [slots,heap,Multiset.card_add,Multiset.card_replicate,Multiset.card_cons,
    Multiset.card_zero,p.vertices,h,p.number]
  omega

end Forests
end Hex.Honey
