import MirrorStop
import SixArms
import MirrorBase
import SpinHub
import SpinStep98

/-! Three mirror axes and threefold rotation. The construction is uniform in the number of extension steps. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow ThreeArms

def WithAxes (A : Finset Pt) := Threefold A ∧ ParityMotion true A A

theorem dihedral_order (hk : 3≤k) (a : Optimal A k) (t : WithAxes A) :
    k=3 ∨ k%24=6 := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨⟨g,u,e⟩,q⟩ := t
  let p : D.ThirdTurn := ⟨g,u,by rw [funext g.action];exact e⟩
  exact p.order_bound hk a q

theorem dihedral_optima (hk : 3≤k) :
    (∃ A, Optimal A k ∧ WithAxes A) ↔ k=3 ∨ k%24=6 := by
  constructor
  · rintro ⟨_,a,u⟩
    exact dihedral_order hk a u
  rintro (rfl|r)
  · refine ⟨_,SpinHub.sharp,⟨rho,⟨rfl,.inl rfl⟩,SpinHub.rotation.symm⟩,sigma,rfl,?_⟩
    decide +kernel
  by_cases p : k=6
  · subst k
    exact ⟨_,MirrorSix.sharp,⟨rho,⟨rfl,.inl rfl⟩,MirrorSix.rotation.symm⟩,
      sigma,rfl,MirrorSix.mirror.symm⟩
  have h : 1≤k/24 := by omega
  have u := MirrorSix.center.realize SpinStep98.step SpinStep98.seed
    (by unfold raised;decide +kernel) h
  rw [show k=6+24*(k/24) by omega]
  exact u

end Hex.Honey
