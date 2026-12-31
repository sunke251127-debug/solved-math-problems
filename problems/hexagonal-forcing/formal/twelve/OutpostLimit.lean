import OutpostPassage

/-! A fixed side histogram yields at most two signatures. If two actually occur their order is 38 or an order 46+4n. In particular 42 always has unique recovery. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World Hex.Frontier
variable {A B : Finset Pt} {k : ℕ} {R : List Ticket} {r s : Ticket} {D : World} {t : D.Gate}
variable {E F : World}

theorem at_most_two (d : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k) (f : Optimal F.A k)
    (g : SameSizes D E) (h : SameSizes D F) :
    D.forkSizes=E.forkSizes ∨ F.forkSizes=D.forkSizes ∨ F.forkSizes=E.forkSizes := by
  by_cases n : D.forkSizes=E.forkSizes
  · exact .inl n
  have q : Ambiguous k := ⟨D,E,a,b,g,n⟩
  have z := least_possible d q
  have v : 3≤k := by omega
  have w := g.dull a b v v n
  obtain ⟨u,Z,m,x⟩ := w.pass a v
  have y := g.move_passage w b v m
  have t := h.move_passage w f v m
  right
  rcases x.limit y t u (mt (g.by_peaks a b v v) n) with j|j
  · exact .inl (h.by_peaks a f v v j.symm).symm
  have e : SameSizes E F := ⟨g.1.symm.trans h.1,fun m => (g.2 m).symm.trans (h.2 m)⟩
  exact .inr (e.by_peaks b f v v j.symm).symm

def Orders (k : ℕ) := k=38 ∨ (46≤k ∧ k%4=2)

theorem shape_of_failure (d : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (g : SameSizes D E) (n : D.forkSizes≠E.forkSizes) :
    Orders k ∧ ∃ Z, Seen D.A Z ∧ ∃ x z y, 70≤x ∧ x<z ∧ z<y ∧ y<x+z ∧
      x%35=0 ∧ z%35=0 ∧ y%35=0 ∧ x+y+z+14=D.A.card ∧
      Z={y,D.A.card-(y-x),D.A.card-(y-z),2*y+14} := by
  have l := least_possible d (show Ambiguous k from ⟨D,E,a,b,g,n⟩)
  have v : 3≤k := by omega
  have w := g.dull a b v v n
  obtain ⟨u,Z,m,x⟩ := w.pass a v
  obtain ⟨s,p⟩ := x.change (g.move_passage w b v m) u (mt (g.by_peaks a b v v) n)
  refine ⟨?_,Z,m,p⟩
  have o := upper v a
  rw [w.1] at o
  have := a.2.2.2.trans (main_result.2.2 _ v).1
  unfold Orders
  unfold Rule at o
  omega

theorem necessary_order (d : 1≤k) (h : Ambiguous k) : Orders k := by
  obtain ⟨_,_,a,b,g,n⟩ := h
  exact (shape_of_failure d a b g n).1

theorem unique_42 (a : Optimal D.A 42) (b : Optimal E.A 42) (g : SameSizes D E) :
    D.forkSizes=E.forkSizes := by
  by_contra n
  have := (shape_of_failure (by decide) a b g n).1
  unfold Orders at this
  omega

end Shores.Delta
end Hex.Honey
