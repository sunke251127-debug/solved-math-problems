import BudCarry

/-! Add protected lower bounds on the numbers of sides in a two-arm assembly. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

variable {m a b n : ℕ}

theorem Yield.limb (h : Yield (S ∪ X) X m n) (w : S ⊆ A)
    (p : Apart (A \ S) X) (d : Apart X Y) : Yield (A ∪ X ∪ Y) X m n := by
  refine h.extend ((union_subset_union w (Subset.refl _)).trans subset_union_left) ?_
  intro x i y j g
  obtain ⟨v,u⟩ := mem_sdiff.mp j
  rcases mem_union.mp v with r|r
  · exact p.symm x i y (mem_sdiff.mpr ⟨(mem_union.mp r).resolve_right
      (fun b => u (mem_union_right _ b)),fun a => u (mem_union_left _ a)⟩) g
  exact d x i y r g

theorem aggregate (z : Yield A (A \ (S ∪ T)) m a)
    (h : Yield (S ∪ X) X m b) (r : Yield (T ∪ Y) Y m n)
    (f : S ⊆ A) (w : T ⊆ A)
    (p : Apart (A \ S) X) (q : Apart (A \ T) Y) (d : Apart X Y) (u : 0<m) :
    a+b+n ≤ (read (A ∪ X ∪ Y) m).card := by
  have hx := h.limb f p d
  have hy := r.limb w q d.symm
  rw [union_right_comm] at hy
  have e : Apart (A \ (S ∪ T)) X := by
    intro x i
    obtain ⟨m,v⟩ := mem_sdiff.mp i
    exact p x (mem_sdiff.mpr ⟨m,fun h => v (mem_union_left _ h)⟩)
  have g : Apart (A \ (S ∪ T)) Y := by
    intro x i
    obtain ⟨m,v⟩ := mem_sdiff.mp i
    exact q x (mem_sdiff.mpr ⟨m,fun h => v (mem_union_right _ h)⟩)
  have t : Yield (A ∪ X ∪ Y) (A \ (S ∪ T)) m a := by
    refine z.extend (subset_union_left.trans subset_union_left) ?_
    intro x i y j
    obtain ⟨c,l⟩ := mem_sdiff.mp j
    rcases mem_union.mp c with o|o
    · exact e _ i _ ((mem_union.mp o).resolve_left l)
    exact g _ i _ o
  exact ((t.sum hx e.disj u).sum hy (disjoint_union_left.mpr ⟨g.disj,d.disj⟩) u).count

end Shores

end Hex.Honey
