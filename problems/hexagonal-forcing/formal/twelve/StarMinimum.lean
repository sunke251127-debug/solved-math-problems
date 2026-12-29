import StarMoves

/-! Minimal index in each class suffices. Ties would be harmless for coverage. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


namespace Desk12
variable {D : Desk12} {q : Quad12}

def keepers (D : Desk12) := D.candidates.filter Quad12.lowest
def shapes (D : Desk12) := D.keepers.map Quad12.draw

structure Lists (D : Desk12) : Prop where
  ax : D.a.map Panel.cells=side6A
  by' : D.b.map Panel.cells=side6B
  cz : D.c.map Panel.cells=side6C
  dw : D.d.map Panel.cells=side6D

structure Normalizes (D : Desk12) : Prop where
  half : D.ByHalf ⟨0,3,false⟩
  swap : D.BySwap ⟨0,0,true⟩
  cross : D.ByCross ⟨0,3,true⟩

theorem Normalizes.complete (h : D.Normalizes) (u : D.Exhaustive)
    (a : D.Located q) : Within D.shapes q.draw.toFinset := by
  let P (n : ℕ) := ∃ z, D.Located z ∧ Congruent z.draw.toFinset q.draw.toFinset ∧ z.rank=n
  have v : ∃ n, P n := ⟨q.rank,q,a,Congruent.refl _,rfl⟩
  obtain ⟨z,y,e,l⟩ := Nat.find_spec v
  have small (r) (g : D.Located r) (m : Congruent z.draw.toFinset r.draw.toFinset) :
      z.rank≤r.rank := by
    rw [l]
    exact Nat.find_min' v ⟨r,g,m.symm.trans e,rfl⟩
  have m : z.lowest=true := decide_eq_true
    ⟨h.half.lower y small,h.swap.lower y small,h.cross.lower y small⟩
  exact ⟨_,List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨u.mem y,m⟩,rfl⟩,e⟩

theorem Normalizes.cover (h : D.Normalizes) (u : D.Exhaustive) (l : D.Lists) :
    Covers4 D.shapes := by
  intro X x Y y Z z W w e
  rw [← l.ax] at x
  rw [← l.by'] at y
  rw [← l.cz] at z
  rw [← l.dw] at w
  obtain ⟨a,i,rfl⟩ := List.mem_map.mp x
  obtain ⟨b,j,rfl⟩ := List.mem_map.mp y
  obtain ⟨c,k,rfl⟩ := List.mem_map.mp z
  obtain ⟨d,n,rfl⟩ := List.mem_map.mp w
  exact h.complete (q:=⟨a,b,c,d⟩) u ⟨i,j,k,n,e⟩

end Desk12

end Hex.Honey.Grow
