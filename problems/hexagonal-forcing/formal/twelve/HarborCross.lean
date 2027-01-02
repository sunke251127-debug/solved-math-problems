import HarborTail

/-! No extra contact is hidden at the cut. The lexicographically last cell is the only cell on the old side adjacent to a new cell. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

theorem induced (h : Meets (A ∪ B)) (u : o ∈ B)
    (s : ∀ p ∈ A, ∀ q ∈ B, Adj p q → p=o ∨ q=o)
    (e : ∀ x ∈ A, x ∈ B → x=o) : Meets B := by
  intro P l x i t y j
  let Q := fun z => (z ∈ B ∧ P z) ∨ (z ∈ A ∧ P o)
  have d : Stable (A ∪ B) Q := by
    rintro p _ q v a (⟨m,f⟩|⟨m,f⟩)
    · rcases mem_union.mp v with r|r
      · refine Or.inr ⟨r,?_⟩
        rcases s q r p m a.symm with z|z
        · exact l p m o u (by rwa [← z]) f
        exact z ▸ f
      exact Or.inl ⟨r,l _ m _ r a f⟩
    rcases mem_union.mp v with r|r
    · exact Or.inr ⟨r,f⟩
    refine Or.inl ⟨r,?_⟩
    rcases s p m q r a with z|z
    · exact l o u q r (by rwa [← z]) f
    exact z.symm ▸ f
  rcases h Q d x (mem_union_right _ i) (.inl ⟨i,t⟩) y (mem_union_right _ j) with z|z
  · exact z.2
  exact (e y z.1 j).symm ▸ z.2

theorem Start.unique (a : Start A) (w : Suffix S) (m : x ∈ A) (n : y ∈ S)
    (j : Adj x y) : x=0 := by
  obtain ⟨i,d⟩ := j
  exact (cut a.bound w.line m n i d.symm).1

theorem Good.meets (a : Good A) : Meets A := by
  obtain ⟨k,_,b⟩ := a
  exact (flat_iff_holeFree.mpr b.1).linked

theorem Start.join (a : Start A) (w : Suffix S) (g : Good (A ∪ insert 0 S)) :
    Dock A (insert 0 S) 0 := by
  have e : ∀ p ∈ A, p ∈ insert (0 : Pt) S → p=0 := by
    intro p m n
    rcases mem_insert.mp n with r|r
    · exact r
    have := (a.bound.2 p m).1
    have := (w.line.2 p r).1
    omega
  have s : ∀ p ∈ A, ∀ q ∈ insert (0 : Pt) S, Adj p q → p=0 ∨ q=0 := by
    intro p m q n d
    rcases mem_insert.mp n with r|r
    · exact .inr r
    exact .inl (a.unique w m r d)
  exact ⟨a.bound.1,mem_insert_self ..,e,s,Good.meets ⟨14,by decide,a.opt⟩,
    induced g.meets (mem_insert_self ..) s e⟩

end Harbors

end Hex.Honey
