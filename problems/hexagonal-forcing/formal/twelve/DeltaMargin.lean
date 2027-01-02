import HarborTicket

/-! A finite component after deletion either stays fixed or absorbs all the new cells. It suffices to test one extreme column of the old shape. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World
variable {A B C X : Finset Pt} {x y p o : Pt} {k : ℕ} {D : World} {t : D.Gate}
structure Rightward (A B : Finset Pt) (o : Pt) : Prop where
  sub : A ⊆ B
  old : ∀ x ∈ B, x.1≤o.1 → x ∈ A
  conn : Meets B

theorem Rightward.limit (h : Rightward A B o) (m : y ∈ B) (n : y ∉ A)
    (v : Adj x y) : o.1 ≤ x.1 := by
  have l : o.1<y.1 := lt_of_not_ge (fun z => n (h.old _ m z))
  obtain ⟨i,rfl⟩ := v
  have w : ∀ j : I, (dir j).1 ≤ 1 := by decide
  have := w i
  rw [Prod.fst_add] at l
  omega

theorem Rightward.fixed (h : Rightward A B o) (l : x ∈ A.erase p)
    (f : component (A.erase p) x=C)
    (e : ∀ y ∈ C, y.1<o.1) : component (B.erase p) x=C := by
  subst C
  obtain ⟨b,d,r,g⟩ := flooded l
  refine flood b (d.trans (erase_subset_erase _ h.sub)) r ?_
  intro w i y j a
  rw [mem_erase] at j
  have k : y ∈ A := by
    by_contra n
    exact not_lt.mpr (h.limit j.2 n a) (e w i)
  exact g w i y (mem_erase.mpr ⟨j.1,k⟩) a

theorem Rightward.large (h : Rightward A B o) (hp : p ∈ A) (l : x ∈ A.erase p)
    (f : component (A.erase p) x=C)
    (e : ∀ y ∈ A, o.1≤y.1 → y ∈ C) : component (B.erase p) x=C ∪ (B \ A) := by
  subst C
  let U := component (A.erase p) x
  let V := component (B.erase p) x
  obtain ⟨b,d,r,g⟩ := flooded l
  have j := erase_subset_erase p h.sub
  obtain ⟨i,_,_,m⟩ := flooded (j l)
  have w : U ⊆ V := by
    intro z a
    exact r (· ∈ V) (fun u _ v q adj uV => m u uV v (j (d q)) adj) _ b i _ a
  have first : V ⊆ U ∪ (B \ A) := by
    intro z a
    have K := (in_component.mp a).2
    refine K (· ∈ U ∪ (B \ A)) ?_ (mem_union_left _ b)
    intro c s v q a z
    by_cases t : v ∈ A
    · apply mem_union_left
      rcases mem_union.mp z with u|u
      · exact g c u v (mem_erase.mpr ⟨(mem_erase.mp q).1,t⟩) a
      exact e v t (h.limit (mem_erase.mp s).2 (mem_sdiff.mp u).2 a.symm)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_erase.mp q).2,t⟩)
  refine Subset.antisymm first (union_subset w ?_)
  intro z a
  have P : z ∈ A ∨ z ∈ V := by
    refine h.conn (fun u => u ∈ A ∨ u ∈ V) ?_ x (mem_erase.mp (j l)).2 (.inr i) z (mem_sdiff.mp a).1
    intro c _ v q u s
    by_cases t : v ∈ A
    · exact .inl t
    have k : c ∈ V := s.elim (fun y => w (e c y (h.limit q t u))) id
    have np : v≠p := by
      intro r
      subst v
      exact t hp
    exact .inr (m _ k _ (mem_erase.mpr ⟨np,q⟩) u)
  exact P.resolve_left (mem_sdiff.mp a).2

end Shores.Delta
end Hex.Honey
