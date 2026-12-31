import DeltaBook

/-! Five branch lengths and the two trivalent signatures. These arithmetic statements will be separated from the geometric realization. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

def cells (n : ℕ) := 14+35*n
def degree (n : ℕ) := 2+4*n
def total (x y z : ℕ) := 3*x+2*y+2*z
def Valid (x y z : ℕ) := 0<x ∧ 0<y ∧ y<z

def face (h x y : ℕ) : Multiset ℕ := {35*(x+y),h-35*x,h-35*y}
def signature (h x y z : ℕ) : Multiset (Multiset ℕ) :=
  {face h x y,face h (x+y) z}
def trace (h x y z : ℕ) : Multiset ℕ :=
  {35*(x+y+z),h-35*z,h-35*y,h-35*x}

theorem area (e : 1≤n) : H (degree n)=cells n := by
  rw [formula]
  unfold sizeFormula degree cells
  split_ifs <;> omega

theorem flip_total : total x z y=total x y z := by unfold total;omega

theorem not_equal (p : Valid x y z) (l : h=cells (total x y z)) :
    signature h x y z≠signature h x z y := by
  intro f
  have c : face h x y ∈ signature h x z y := by rw [← f];simp [signature]
  have u : 35*(x+y) ∈ face h x y := by simp [face]
  unfold Valid at p
  unfold cells total at l
  simp only [signature,Multiset.mem_cons,Multiset.mem_singleton] at c
  rcases c with c|c <;> rw [c] at u <;> simp [face] at u <;> omega

theorem trace_same (h x y z : ℕ) : trace h x z y=trace h x y z := by
  unfold trace
  rw [show x+z+y=x+y+z by omega,Multiset.cons_swap (h-35*y) (h-35*z)]

theorem recovered (p : Valid x y z) (q : Valid u v w)
    (e : total x y z=total u v w) (l : h=cells (total x y z))
    (f : trace h x y z=trace h u v w) : x=u ∧ y=v ∧ z=w := by
  have b : 35*(x+y+z) ∈ trace h u v w := by rw [← f];simp [trace]
  unfold Valid at p q
  unfold cells total at l
  unfold total at e
  simp only [trace,Multiset.mem_cons,Multiset.mem_singleton] at b
  have r : 35*(x+y+z)=35*(u+v+w) := by omega
  have a : x=u := by omega
  subst u
  unfold trace at f
  rw [r] at f
  have j := (Multiset.cons_inj_right _).mp f
  rw [Multiset.cons_swap (h-35*y) (h-35*x),Multiset.cons_swap (h-35*z) (h-35*x),
    Multiset.cons_swap (h-35*v) (h-35*x),Multiset.cons_swap (h-35*w) (h-35*x)] at j
  have t := (Multiset.cons_inj_right _).mp j
  have i : h-35*y ∈ ({h-35*w,h-35*v} : Multiset ℕ) := by rw [← t];simp
  simp at i
  omega

end Shores.Five
end Hex.Honey
