import BoxTail
import ConnectTail

/-! The 13 and 14 families use four 22-cell connectors before the first 35-cell repeat. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
variable {z : ℤ}

structure SocketCenter (A : Finset Pt) (k : ℕ) (z : ℤ) : Prop where
  pack : Steady A (four z (socket 3 z)) (k-2) ((35*k-14)/4)
  sym : symmetric z A
  line : ∀ p ∈ A \ socket 3 z, p.1+p.2≤3+z

structure Side (X : Finset Pt) (z : ℤ) : Prop where
  free : Limb (socket 3 z) X true 3
  next : Connector (socket 3 z) X (socket 10 z) 3
  size : X.card=22
  space : sector z X
  line : ∀ p ∈ (socket 3 z ∪ X) \ socket 10 z, p.1+p.2≤10+z

theorem SocketCenter.add (a : SocketCenter A k z) (l : k=3 ∨ k=4)
    (x : Limb (socket 3 z) X true (3+4*n)) (r : X.card=22+35*n)
    (w : Apart (A \ socket 3 z) X) (s : sector z X) :
    Attained (k+10+16*n) := by
  have lo : 3≤k := by omega
  have h := box_exists (fixed:=true) a.pack a.sym x r w s (by omega)
    (by rw [(main_result.2.2 _ (by omega)).1];rcases l with rfl|rfl <;> omega)
  rw [show k-2+4*(3+4*n)=k+10+16*n by omega] at h
  exact h

theorem SocketCenter.extend (a : SocketCenter A k z) (l : k=3 ∨ k=4) (u : 0≤z)
    (w : Side X z) (e : Apart (A \ socket 3 z) X) (n : ℕ) :
    Attained (k+10+16*n) := by
  by_cases m : n=0
  · subst n
    exact a.add (n:=0) l w.free w.size e w.space
  obtain ⟨Y,t⟩ := tail_exists (by omega : 1≤n) (by decide : (1:ℤ)≤10)
    (by omega : z+4≤10+2*z)
  have f := t.safe w.line
  have cost := w.next.join t.cost f
  have mem : Disjoint X Y := (disjoint_patch t.cost.clear f).mono_left subset_union_right
  apply a.add l cost
  · rw [card_union_of_disjoint mem,w.size,t.size]
  · have g : Apart (A \ socket 3 z) Y :=
      t.safe (fun p v => by have := a.line _ v; omega)
    exact e.add g
  intro p h
  exact (mem_union.mp h).elim (w.space p) (t.space p)

end Hex.Honey.FourArms
