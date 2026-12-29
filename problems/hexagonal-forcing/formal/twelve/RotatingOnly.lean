import SpinAlone
import DihedralSpectrum

/-! Existence of each of the two possible symmetry types containing a 120-degree rotation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow ThreeArms

def OnlyThree (A : Finset Pt) := Threefold A ∧ ¬ParityMotion true A A

theorem only_three_optima (hk : 3≤k) :
    (∃ A, Optimal A k ∧ OnlyThree A) ↔ 6≤k ∧ (k%12=3 ∨ k%12=6) := by
  constructor
  · rintro ⟨A,a,t,r⟩
    have e := threefold_residue hk a t
    have n : k≠3 := by
      rintro rfl
      exact r (mirror_at_three a t)
    exact ⟨by omega,e⟩
  rintro ⟨p,d⟩
  by_cases u : k=6
  · subst k
    exact ⟨_,SpinSix.sharp,⟨rho,⟨rfl,.inl rfl⟩,SpinSix.rotation.symm⟩,chiral_six⟩
  have h : 1≤k/12 := by omega
  rcases d with d|d
  · have y := chiral_step _ h (by decide : 0≤1) SpinStep98.seed (by decide +kernel)
    rw [show 3+12*(k/12)+3*0=k by omega] at y
    exact y
  have y := chiral_step _ h (by decide : 1≤1) SpinEnd86.seed (by decide +kernel)
  rw [show 3+12*(k/12)+3*1=k by omega] at y
  exact y

theorem two_rotation_types (hk : 3≤k) :
    ((∃ A, Optimal A k ∧ WithAxes A) ∧ ∃ B, Optimal B k ∧ OnlyThree B) ↔
      k%24=6 := by
  rw [dihedral_optima hk,only_three_optima hk]
  omega

end Hex.Honey
