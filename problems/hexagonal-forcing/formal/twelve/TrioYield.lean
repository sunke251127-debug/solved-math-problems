import TrioBase
import BudArms

/-! Keep every private end outside the three openings and every private end supplied by an incoming arm. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores
open Grow
variable {A X Y Z S T U : Finset Pt} {m a b c d : ℕ} {p : Pt}

theorem aggregate3 (q : Yield A (A \ (S ∪ (T ∪ U))) m a)
    (h : Yield (S ∪ X) X m b) (r : Yield (T ∪ Y) Y m c) (j : Yield (U ∪ Z) Z m d)
    (s : S ⊆ A) (t : T ⊆ A) (u : U ⊆ A)
    (fx : Apart (A \ S) X) (fy : Apart (A \ T) Y) (fz : Apart (A \ U) Z)
    (xy : Apart X Y) (xz : Apart X Z) (yz : Apart Y Z) (v : Disjoint A X) (w : 0<m) :
    a+b+c+d ≤ (read (A ∪ X ∪ Y ∪ Z) m).card := by
  have e : Apart (A \ (S ∪ (T ∪ U))) X := by
    intro x i
    obtain ⟨n,l⟩ := mem_sdiff.mp i
    exact fx _ (mem_sdiff.mpr ⟨n,fun k => l (mem_union_left _ k)⟩)
  have z : Yield (A ∪ X) (A \ (S ∪ (T ∪ U))) m a := by
    refine q.extend subset_union_left ?_
    intro x i y j
    obtain ⟨o,l⟩ := mem_sdiff.mp j
    exact e _ i _ ((mem_union.mp o).resolve_left l)
  have hx : Yield (A ∪ X) X m b := by
    have y := h.limb (Y:=∅) s fx (by intro x _ y m; exact (notMem_empty _ m).elim)
    simpa using y
  have l : Yield (A ∪ X) ((A ∪ X) \ (T ∪ U)) m (a+b) := by
    apply (z.sum hx e.disj w).widen
    intro x i
    rcases mem_union.mp i with n|n
    · obtain ⟨g,y⟩ := mem_sdiff.mp n
      exact mem_sdiff.mpr ⟨mem_union_left _ g,fun i => y (mem_union_right _ i)⟩
    exact mem_sdiff.mpr ⟨mem_union_right _ n,fun i =>
      disjoint_left.mp v ((mem_union.mp i).elim (fun g => t g) (fun g => u g)) n⟩
  exact aggregate l r j (t.trans subset_union_left) (u.trans subset_union_left)
    (left_more fy xy) (left_more fz xz) yz w

theorem Slot.three (r : Slot A S p) (s : S ⊆ A) (st : Apart S T) (su : Apart S U)
    (h : Hooks p S X) (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (w : Apart (A \ U) Z)
    (g : Apart X Y) (f : Apart X Z) (l : Meets (S ∪ X)) :
    Ray (A ∪ X ∪ Y ∪ Z) S X := by
  have o : Apart (A \ (T ∪ U)) (Y ∪ Z) := by
    have a : Apart (A \ (T ∪ U)) Y := by
      intro x i
      obtain ⟨m,y⟩ := mem_sdiff.mp i
      exact v x (mem_sdiff.mpr ⟨m,fun h => y (mem_union_left _ h)⟩)
    have b : Apart (A \ (T ∪ U)) Z := by
      intro x i
      obtain ⟨m,y⟩ := mem_sdiff.mp i
      exact w x (mem_sdiff.mpr ⟨m,fun h => y (mem_union_right _ h)⟩)
    exact a.add b
  rw [union_assoc (A ∪ X)]
  exact r.ray s (st.add su) h u o (g.add f) l

end Shores
end Hex.Honey
