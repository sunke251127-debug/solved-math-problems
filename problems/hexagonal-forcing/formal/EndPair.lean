import ChartRing
import Sight

/-! A terminal and one of the two-side contacts, written in its local
coordinates. The hinge belongs to the colour opposite the free tips. -/
namespace Hex.Honey
open Finset
variable {c : Bool} {T R : Finset Pt} {F : Chart c} {p q v w : Pt}

structure Narrow (T R : Finset Pt) (c : Bool) : Prop extends EndEquality T R c where
  size : ∀ p ∈ contact R T, degreeA T p=2
  sparse : ∀ p ∈ contact R T, ∀ q ∈ contact R T, ¬Adj p q

structure EndPair (T R : Finset Pt) (F : Chart c) : Prop where
  at0 : F.f (0,0) ∈ R
  first : F.f (1,0) ∈ T
  second : F.f (0,1) ∈ T

theorem neighbours_two (m : p ∈ T) (n : q ∈ T) (a : Adj v p) (b : Adj v q)
    (u : p ≠ q) (e : degreeA T v=2) : nbr v ∩ T={p,q} := by
  rw [degree_nbr] at e
  exact (eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨mem_nbr.mpr a,m⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr b,n⟩))) (by rw [e];simp [u])).symm

theorem Narrow.third (N : Narrow T R c)
    (a : Adj v p) (b : Adj v q) (d : Adj v w) (h : p ≠ q) (j : w ≠ p) (k : w ≠ q)
    (mp : p ∈ T) (mq : q ∈ T) (mw : w ∈ T) : v ∉ R := by
  intro r
  have e := neighbours_two mp mq a b h (N.size v (in_contact.mpr ⟨r,p,mp,a⟩))
  have g : w ∈ nbr v ∩ T := mem_inter.mpr ⟨mem_nbr.mpr d,mw⟩
  simp [e,j,k] at g

theorem Chart.no_adj {x y} (F : Chart c) (h : ¬Adj x y) : ¬Adj (F.f x) (F.f y) := by
  intro a
  obtain ⟨i,t⟩ := F.back a
  exact h ⟨i,(F.inj t).symm⟩

namespace EndPair
variable (E : EndPair T R F)
include E

theorem swap : EndPair T R F.swap := ⟨E.at0,E.second,E.first⟩
theorem touch : F.f (0,0) ∈ contact R T :=
  in_contact.mpr ⟨E.at0,_,E.first,F.adj (p:=(0,0)) (q:=(1,0)) (by decide +kernel)⟩

theorem two (N : Narrow T R c) : nbr (F.f (0,0)) ∩ T={F.f (1,0),F.f (0,1)} :=
  neighbours_two E.first E.second (F.adj (by decide +kernel)) (F.adj (by decide +kernel))
    (F.ne (by decide +kernel)) (N.size _ E.touch)

theorem edge_blank (N : Narrow T R c) : F.f (1,-1) ∉ T ∪ R := by
  intro m
  have a : Adj (F.f (0,0)) (F.f (1,-1)) := F.adj (by decide +kernel)
  rcases mem_union.mp m with t|t
  · have w := mem_inter.mpr ⟨mem_nbr.mpr a,t⟩
    rw [E.two N,mem_insert,mem_singleton] at w
    exact w.elim (F.ne (by decide +kernel)) (F.ne (by decide +kernel))
  · exact N.sparse _ E.touch _ (in_contact.mpr ⟨t,_,E.first,F.adj (by decide +kernel)⟩) a

theorem cap (N : Narrow T R c) :
    F.f (2,-1) ∈ T → F.f (2,0) ∉ T ∧ F.f (1,1) ∉ T := by
  have h := F.local_cap N.toEndEquality E.first
  have z : F.f (0,0) ∉ T := disjoint_right.mp N.apart E.at0
  have g : F.f (1,-1) ∉ T := fun e => E.edge_blank N (mem_union_left _ e)
  have f : F.mask T (1,0) = mask6 (decide (F.f (2,0) ∈ T)) (decide (F.f (1,1) ∈ T))
      true false false (decide (F.f (2,-1) ∈ T)) := by
    funext i
    rcases (show ∀ x : I, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 by decide +kernel) i with
      rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · exact decide_eq_true E.second
    · exact decide_eq_false z
    · exact decide_eq_false g
    · rfl
  rw [f] at h
  intro m
  rw [decide_eq_true m] at h
  by_cases a : F.f (2,0) ∈ T <;> by_cases b : F.f (1,1) ∈ T <;>
    simp only [a,b,decide_true,decide_false] at h
  · exact False.elim ((by decide +kernel : ¬six (mask6 true true true false false true) ≤
        2+six (fullAt (mask6 true true true false false true) true)) h)
  · exact False.elim ((by decide +kernel : ¬six (mask6 true false true false false true) ≤
        2+six (fullAt (mask6 true false true false false true) true)) h)
  · exact False.elim ((by decide +kernel : ¬six (mask6 false true true false false true) ≤
        2+six (fullAt (mask6 false true true false false true) true)) h)
  · exact ⟨a,b⟩

theorem tip (N : Narrow T R c) (a : F.f (2,-1) ∉ T) (b : F.f (2,0) ∉ T)
    (d : F.f (1,1) ∉ T) : nbr (F.f (1,0)) ∩ T={F.f (0,1)} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨mem_nbr.mpr (F.adj (by decide +kernel)),E.second⟩))
  intro w m
  obtain ⟨u,t⟩ := mem_inter.mp m
  obtain ⟨j,rfl⟩ := F.back (mem_nbr.mp u)
  have g : F.f (1,-1) ∉ T := fun e => E.edge_blank N (mem_union_left _ e)
  rcases (show ∀ x : I, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 by decide +kernel) j with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact (b t).elim
  · exact (d t).elim
  · exact mem_singleton.mpr rfl
  · exact (disjoint_right.mp N.apart E.at0 t).elim
  · exact (g t).elim
  · exact (a t).elim

end EndPair
end Hex.Honey
