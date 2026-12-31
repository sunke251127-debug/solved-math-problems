import MeteredTail
import BoxExtra

/-! A 22-cell connector and any number of 35-cell steps, with the exact supports of the resulting arm. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {z : ℤ}

def Reach (X : Finset Pt) (z : ℤ) (n : ℕ) :=
  Bounds X 5 (12+11*n) (z-3) (z+1+2*n) (z+4) (z+11+13*n)

structure Toe (X : Finset Pt) (z : ℤ) : Prop where
  free : Limb (socket 3 z) X true 3
  next : Connector (socket 3 z) X (socket 10 z) 3
  size : X.card=22
  endpt : Reach X z 0
  line : ∀ p ∈ (socket 3 z ∪ X) \ socket 10 z, p.1+p.2≤10+z

theorem Side.toe (e : Side X z) (w : Reach X z 0) : Toe X z :=
  ⟨e.free,e.next,e.size,w,e.line⟩

theorem Toe.grow (x : Toe X z) (e : Apart (A \ socket 3 z) X)
    (h : 0≤z) (q : ∀ p ∈ A \ socket 3 z, p.1+p.2≤3+z) (n : ℕ) :
    ∃ Y, Limb (socket 3 z) Y true (3+4*n) ∧ Y.card=22+35*n ∧
      Apart (A \ socket 3 z) Y ∧ Reach Y z n := by
  by_cases m : n=0
  · subst n
    exact ⟨X,x.free,x.size,e,x.endpt⟩
  obtain ⟨Y,t,w⟩ := measured_tail (by omega : 1≤n) (by decide : (1:ℤ)≤10)
    (by omega : z+4≤10+2*z)
  have f := t.safe x.line
  have cost := x.next.join t.cost f
  have mem : Disjoint X Y := (disjoint_patch t.cost.clear f).mono_left subset_union_right
  have g : Apart (A \ socket 3 z) Y := t.safe (fun p v => by have := q _ v; omega)
  refine ⟨_,cost,?_,e.add g,?_⟩
  · rw [card_union_of_disjoint mem,x.size,t.size]
  have a := x.endpt
  unfold Reach at a ⊢
  unfold Measure at w
  convert a.join w using 1 <;> omega

end Hex.Honey.FourArms
