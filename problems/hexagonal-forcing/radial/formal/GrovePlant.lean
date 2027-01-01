import GroveTree

/-! Construct a genuine forest by peeling a root and promoting its children. In particular the incidence equations have no cyclic or disconnected extra solutions. -/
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

def Narrow (K : Rows) := ∀ C ∈ K, C.card=5

theorem Stock.peel (p : Stock (j ::ₘ M) U K) (r : Narrow K) :
    ∃ (V W : Multiset ℕ) (P : Rows), V.card≤5 ∧ V.sum+1=j ∧ U=j ::ₘ W ∧
      Stock (V+M) W P ∧ Narrow P ∧ P.card+1=K.card := by
  have d := p.nodes.trans p.inventory
  rw [Multiset.cons_add] at d
  have h : j ∈ K.map node := d.symm ▸ Multiset.mem_cons_self _ _
  obtain ⟨C,c,f⟩ := Multiset.mem_map.mp h
  obtain ⟨P,q⟩ := Multiset.exists_cons_of_mem c
  let V := C.filter fun a => a≠0
  have z : V.card≤5 := (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (r _ c)
  have m : V.sum+1=j := by rw [show V.sum=C.sum from sum_clean C];exact f
  have a : U=j ::ₘ P.map node := by rw [← p.nodes,q,Multiset.map_cons,f]
  refine ⟨V,P.map node,P,z,m,a,⟨rfl,?_⟩,?_,by rw [q,Multiset.card_cons]⟩
  · rw [q,Multiset.map_cons,f] at d
    have l := (Multiset.cons_inj_right _).mp d
    rw [l,children,Multiset.sum_cons,Multiset.filter_add]
    unfold V children
    ac_rfl
  intro A v
  exact r _ (q.symm ▸ Multiset.mem_cons_of_mem v)

theorem Stock.plant_aux (p : Stock M U K) (r : Narrow K) (m : K.card=n) :
    Nursery M U := by
  induction n generalizing M U K with
  | zero =>
    rw [Multiset.card_eq_zero.mp m] at p
    have h := p.nodes
    simp only [Multiset.map_zero] at h
    have a := p.inventory
    simp only [children,Multiset.sum_zero,Multiset.filter_zero,add_zero] at a
    rw [← a,← h]
    exact Nursery.nil
  | succ n ih =>
    induction M using Multiset.induction_on with
    | empty =>
      have e := p.size
      rw [Multiset.sum_zero] at e
      omega
    | @cons j M _ =>
      obtain ⟨V,W,P,a,b,u,f,g,c⟩ := p.peel r
      obtain ⟨X,Y,d,v,w⟩ := (ih f g (by omega)).split
      rw [u,d,← b]
      exact Nursery.cons v a w

end Forests
end Hex.Honey
