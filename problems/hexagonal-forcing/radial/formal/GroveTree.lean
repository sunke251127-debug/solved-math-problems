import GroveTotals

/-! An inductive model of a forest. The multiset on the left consists of component sizes, the one on the right counts every rooted subtree. -/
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

inductive Nursery : Multiset ℕ → Multiset ℕ → Prop where
  | nil : Nursery 0 0
  | cons {W V R S : Multiset ℕ} (small : Nursery W V) (slots : W.card≤5)
      (rest : Nursery R S) : Nursery ((W.sum+1) ::ₘ R) ((W.sum+1) ::ₘ (V+S))

theorem Nursery.join (p : Nursery M U) (q : Nursery W T) : Nursery (M+W) (U+T) := by
  induction p with
  | nil => simpa using q
  | cons left size _ _ ih =>
    rw [Multiset.cons_add,Multiset.cons_add,add_assoc]
    exact Nursery.cons left size ih

theorem Nursery.first (p : Nursery M U) (e : M=j ::ₘ L) :
    ∃ V R S : Multiset ℕ, V.card≤5 ∧ V.sum+1=j ∧ Nursery V R ∧
      Nursery L S ∧ U=j ::ₘ (R+S) := by
  induction p generalizing L with
  | nil => simp at e
  | @cons W V R S a b c _ ih =>
    by_cases d : W.sum+1=j
    · rw [d] at e ⊢
      rw [← (Multiset.cons_inj_right _).mp e]
      exact ⟨W,V,S,b,d,a,c,rfl⟩
    have m : j ∈ R := by
      have h : j ∈ (W.sum+1) ::ₘ R := e.symm ▸ Multiset.mem_cons_self _ _
      exact (Multiset.mem_cons.mp h).resolve_left (Ne.symm d)
    obtain ⟨P,l⟩ := Multiset.exists_cons_of_mem m
    obtain ⟨F,G,H,k,f,g,h,q⟩ := ih l
    rw [l,Multiset.cons_swap] at e
    have r := (Multiset.cons_inj_right _).mp e
    rw [← r]
    refine ⟨F,G,(W.sum+1) ::ₘ (V+H),k,f,g,Nursery.cons a b h,?_⟩
    rw [q,Multiset.add_cons,Multiset.cons_swap,Multiset.add_cons]
    simp only [cons_plus]
    ac_rfl

theorem Nursery.split (p : Nursery (M+L) U) :
    ∃ V W, U=V+W ∧ Nursery M V ∧ Nursery L W := by
  induction M using Multiset.induction_on generalizing U with
  | empty =>
    rw [zero_add] at p
    exact ⟨0,U,(zero_add _).symm,Nursery.nil,p⟩
  | @cons a M ih =>
    obtain ⟨V,R,S,h,v,r,s,u⟩ := p.first (Multiset.cons_add _ _ _)
    obtain ⟨Y,Z,t,f,g⟩ := ih s
    refine ⟨(V.sum+1) ::ₘ (R+Y),Z,?_,by rw [← v];exact Nursery.cons r h f,g⟩
    rw [u,t,Multiset.cons_add,v,add_assoc]

end Forests
end Hex.Honey
