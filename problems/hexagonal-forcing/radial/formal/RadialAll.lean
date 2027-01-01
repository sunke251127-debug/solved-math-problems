import RadialProduct
import RadialSingles

/-! A finite set for every order. Membership is equivalent to realization by an area-minimizing hexagonal system and includes the empty grouping. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Single
variable {X : Multiset ℕ}

def singles (k : ℕ) :=
  if 9≤k ∧ k%4=1 then firstList ((k-9)/4)
  else if 10≤k ∧ k%4=2 then secondList ((k-10)/4)
  else ∅

def doubles (k : ℕ) := if k%4=2 then pairCatalog (k/4) else ∅

def singleKey (X : Multiset ℕ) : Multiset (Multiset ℕ) := {X}

def catalog (k : ℕ) :=
  insert (0 : Multiset (Multiset ℕ)) ((singles k).image singleKey ∪ doubles k)

theorem single_iff (d : 1≤k) : X∈singles k ↔ Occurs k {X} := by
  rw [sole_iff d]
  constructor
  · unfold singles
    split
    · exact fun p => Or.inl ⟨_,by omega,p⟩
    split
    · exact fun p => Or.inr ⟨_,by omega,p⟩
    simp
  rintro (⟨n,rfl,v⟩|⟨n,rfl,v⟩)
  · rwa [singles,if_pos (by omega),show (9+4*n-9)/4=n by omega]
  rwa [singles,if_neg (by omega),if_pos (by omega),show (10+4*n-10)/4=n by omega]

theorem double_iff (d : 1≤k) : F∈doubles k ↔ Occurs k F ∧ F.card=2 := by
  rw [doubles]
  split
  · rw [pair_exact,show Shores.Five.degree (k/4)=k by unfold Shores.Five.degree;omega]
  refine ⟨by simp,?_⟩
  rintro ⟨a,s⟩
  obtain ⟨n,_,_,_,p,_⟩ := (pairs_iff d s).mp a
  unfold Shores.Five.degree at p
  omega

theorem empty_case (d : 3≤k) : Occurs k 0 := by
  obtain ⟨A,o,w⟩ := Shores.Delta.lower d (show Rule k 0 from .inl rfl)
  obtain ⟨D,rfl,_⟩ := Good.world ⟨k,d,o⟩
  have c : (D.forks 3).card=0 := by rw [D.forks_value d o,w]
  exact ⟨D,o,by simp [forkSizes,card_eq_zero.mp c]⟩

theorem catalog_iff (d : 3≤k) : F∈catalog k ↔ Occurs k F := by
  have l : 1≤k := by omega
  rw [catalog,mem_insert,mem_union,mem_image,double_iff l]
  constructor
  · rintro (rfl|⟨X,u,rfl⟩|⟨o,_⟩)
    · exact empty_case d
    · exact (single_iff l).mp u
    exact o
  intro h
  have a : F.card≤2 := by
    obtain ⟨D,o,rfl⟩ := h
    rw [forkSizes,Multiset.card_map]
    have s := D.fork_readout d o
    change (D.forks 3).card≤2
    omega
  rcases (show F.card=0 ∨ F.card=1 ∨ F.card=2 by omega) with e|e|e
  · exact Or.inl (Multiset.card_eq_zero.mp e)
  · obtain ⟨X,rfl⟩ := Multiset.card_eq_one.mp e
    exact Or.inr (Or.inl ⟨X,(single_iff l).mpr h,rfl⟩)
  exact Or.inr (Or.inr ⟨h,e⟩)

theorem catalog_size (d : 3≤k) :
    (catalog k).card=(singles k).card+(doubles k).card+1 := by
  have m : ∀ F∈(singles k).image singleKey, F.card=1 := by
    intro F s
    obtain ⟨X,_,rfl⟩ := mem_image.mp s
    exact Multiset.card_singleton _
  have l : ∀ F∈doubles k, F.card=2 := fun _ e => ((double_iff (by omega : 1≤k)).mp e).2
  have g : Disjoint ((singles k).image singleKey) (doubles k) := by
    apply disjoint_left.mpr
    intro F u v
    have := m _ u
    have := l _ v
    omega
  have t : (0 : Multiset (Multiset ℕ)) ∉ (singles k).image singleKey ∪ doubles k := by
    intro t
    rcases mem_union.mp t with t|t
    · simpa using m _ t
    simpa using l _ t
  have i : Function.Injective singleKey := fun _ _ h => Multiset.singleton_inj.mp h
  rw [catalog,card_insert_of_notMem t,card_union_of_disjoint g,card_image_of_injective _ i]

end Radial
end Hex.Honey
