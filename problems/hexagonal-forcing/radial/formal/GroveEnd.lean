import GroveFormula
import GrovePlant

/-! The full reduction of an actual ambiguity. No rooted tree decomposition or child-slot bound is assumed on either input board. -/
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

theorem Reading.plant (p : Reading n x y z T U K) : Nursery (roots x y z) U :=
  p.stock.plant_aux (fun _ h => (p.range_ok.2 _ h).1) p.number

theorem Nursery.count (p : Nursery M U) : U.card=M.sum := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih iq =>
    rw [Multiset.card_cons,Multiset.card_add,ih,iq,Multiset.sum_cons]
    omega

theorem Nursery.empty (p : Nursery 0 U) : U=0 := by
  rw [← Multiset.card_eq_zero,p.count,Multiset.sum_zero]

theorem Nursery.support (p : Nursery M U) (m : j ∈ U) :
    1≤j ∧ ∃ a ∈ M, j≤a := by
  induction p with
  | nil => simp at m
  | @cons W V R S a b c h l =>
    rw [Multiset.mem_cons,Multiset.mem_add] at m
    rcases m with m|m|m
    · exact ⟨by omega,_,Multiset.mem_cons_self _ _,by omega⟩
    · obtain ⟨e,t,f,g⟩ := h m
      have y := mem_child f
      unfold node at y
      exact ⟨e,_,Multiset.mem_cons_self _ _,by omega⟩
    obtain ⟨e,t,f,g⟩ := l m
    exact ⟨e,t,Multiset.mem_cons_of_mem f,g⟩

theorem Reading.bound (p : Reading n x y z T U K) (m : j ∈ U) :
    1≤j ∧ j≤x+z ∧ 2*j<n := by
  obtain ⟨a,b,c,d⟩ := p.plant.support m
  obtain ⟨u,v,w,f⟩ := p.params
  simp only [roots,extras,Multiset.mem_cons,Multiset.notMem_zero,or_false] at c
  omega

theorem forest_reduction (l : 1≤k) (p : AmbiguousRecord k Z T) :
    ∃ (n x y z : ℕ) (U : Multiset ℕ), k=degree n ∧ Shores.Five.Valid x y z ∧
      n=total x y z ∧ Z=Shores.Five.trace (cells n) x y z ∧
      Nursery (roots x y z) U ∧ U.card=n ∧
      (∀ j ∈ U, 1≤j ∧ j≤x+z ∧ 2*j<n) ∧
      (∀ j, 1≤j → j≤n → Radial.query (35*j-11) T=U.count j) ∧
      T+(extras x y z).map times=complete n x y z U := by
  obtain ⟨n,x,y,z,U,K,s,e,h⟩ := describe l p
  refine ⟨n,x,y,z,U,s,h.valid,h.order,e,h.plant,h.vertices,fun _ => h.bound,?_,h.table⟩
  intro j b d
  rw [show 35*j-11=unitWidth j+2 by unfold unitWidth;omega,query_shift,h.mark ⟨b,d⟩]

end Forests
end Hex.Honey
