import CinderForm

/-! At a fixed excess multiset the distinct completions are indexed by a single selected deficit. The order of the two remaining parts makes no difference. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

def Picks (n x y z u : ℕ) : Prop :=
  (u=x ∨ u=y ∨ u=z) ∧ 2*(x+y+z)≤n+u

theorem visible (p : Fits n x y z) (q : Fits n u v w) (l : h=cells n)
    (e : trace h x y z=trace h u v w) : x+y+z=u+v+w := by
  have b : 35*(x+y+z) ∈ trace h u v w := by rw [← e];simp [trace]
  unfold Fits at p q
  unfold cells at l
  simp only [trace,Multiset.mem_cons,Multiset.mem_singleton] at b
  omega

theorem selection (p : Fits n x y z) (q : Fits n u v w) (l : h=cells n)
    (e : trace h x y z=trace h u v w) : Picks n x y z w := by
  have a := visible p q l e
  have b : h-35*w ∈ trace h x y z := by rw [e];simp [trace]
  unfold Fits at p q
  unfold cells at l
  unfold Picks
  simp only [trace,Multiset.mem_cons,Multiset.mem_singleton] at b
  omega

theorem same_pick (p : Fits n x y z) (q : Fits n u v w) (l : h=cells n)
    (e : trace h x y z=trace h u v w) :
    signature h x y z=signature h u v w ↔ z=w := by
  have r := visible p q l e
  constructor
  · intro f
    have i : face h x y ∈ signature h u v w := by rw [← f];simp [signature]
    have b : 35*(x+y) ∈ face h x y := by simp [face]
    unfold Fits at p q
    unfold cells at l
    simp only [signature,Multiset.mem_cons,Multiset.mem_singleton] at i
    rcases i with i|i <;> rw [i] at b <;> simp [face] at b <;> omega
  intro f
  subst w
  have s : x+y=u+v := by omega
  unfold trace at e
  rw [r] at e
  have t := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp e)
  have i : h-35*y ∈ ({h-35*v,h-35*u} : Multiset ℕ) := by rw [← t];simp
  simp at i
  unfold Fits at p q
  unfold cells at l
  rcases (show (x=u ∧ y=v) ∨ (x=v ∧ y=u) by omega) with ⟨i,j⟩|⟨i,j⟩
  · subst u; subst v; rfl
  subst u
  subst v
  unfold signature face
  rw [show x+y=y+x by omega,Multiset.pair_comm (h-35*x) (h-35*y)]

end Shores.Five
end Hex.Honey
