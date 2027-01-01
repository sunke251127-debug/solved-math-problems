import GroveTotals

/-! Zeros can be recovered from the cardinality of the incidence multiset. -/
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

theorem zero_split (M : Multiset ℕ) :
    M=M.filter (fun j => j≠0)+Multiset.replicate (M.count 0) 0 := by
  have e := Multiset.filter_add_not (fun j : ℕ => j≠0) M
  simp only [not_ne_iff,Multiset.filter_eq'] at e
  exact e.symm

theorem Reading.child_count (p : Reading n x y z T U K) :
    (children K).card+5=n := by
  have u := p.vertices
  rw [p.inventory,Multiset.card_add] at u
  simp only [roots,extras,Multiset.card_cons,Multiset.card_zero] at u
  omega

theorem Reading.clear_rows (p : Reading n x y z T U K) :
    K.sum=children K+Multiset.replicate (4*n+5) 0 := by
  have h := card_rows K (fun i v => (p.range_ok.2 _ v).1)
  have a : K.sum=children K+Multiset.replicate (K.sum.count 0) 0 := zero_split _
  have b := congrArg Multiset.card a
  rw [Multiset.card_add,Multiset.card_replicate] at b
  rw [p.number] at h
  have := p.child_count
  have c : K.sum.count 0=4*n+5 := by omega
  rwa [c] at a

theorem Reading.fill (p : Reading n x y z T U K) :
    slots x y z U K+extras x y z=Multiset.replicate (6*n+6) 0+{x+y+z}+U := by
  have e : Multiset.replicate 1 (0:ℕ)={0} := rfl
  rw [slots,p.vertices,p.clear_rows,p.inventory,
    show 6*n+6=2*n+(4*n+5)+1 by omega,Multiset.replicate_add,
    Multiset.replicate_add,e]
  simp only [heap,roots,cons_plus,add_zero,Multiset.replicate_add]
  ac_rfl

end Forests
end Hex.Honey
