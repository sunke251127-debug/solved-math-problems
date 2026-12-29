import SpinHub
import SpinSix
import SpinStep98
import SpinEnd86

/-! An exact spectrum for threefold symmetry. The cases with zero
extension steps are supplied directly by two finite witnesses. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow ThreeArms

theorem threefold_optima (hk : 3≤k) :
    (∃ A, Optimal A k ∧ Threefold A) ↔ k%12=3 ∨ k%12=6 := by
  constructor
  · rintro ⟨_,a,t⟩
    exact threefold_residue hk a t
  intro h
  by_cases p : 1≤k/12
  · rcases h with h|h
    · have e := SpinHub.origin.realizes SpinStep98.step SpinStep98.seed p (by decide)
      rwa [show 3+12*(k/12)+3*0=k by omega] at e
    have e := SpinHub.origin.realizes SpinStep98.step SpinEnd86.seed p (by decide)
    rwa [show 3+12*(k/12)+3*1=k by omega] at e
  rcases show k=3 ∨ k=6 by omega with rfl|rfl
  · exact ⟨_,SpinHub.sharp,ThreeArms.rho,⟨rfl,.inl rfl⟩,SpinHub.rotation.symm⟩
  exact ⟨_,SpinSix.sharp,ThreeArms.rho,⟨rfl,.inl rfl⟩,SpinSix.rotation.symm⟩

end Hex.Honey
