import AxisExclude
import EvenFour
import SameSeed5
import SameSeed6
import SameSeed9
import SameSeed10
import SameStep3
import SameStep4
import SameStep5
import SameStep6
import SameStep9
import SameStep10

/-! All orders carrying a single colour-preserving reflection, without a rotational symmetry. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow

theorem long_even (m : 9≤k) (u : k%8≠7) (v : k%8≠0) :
    Realized k (SingleAxis false) := by
  let n := (k-9)/8
  have h : k=9+8*n ∨ k=10+8*n ∨ k=3+8*(n+1) ∨ k=4+8*(n+1) ∨
      k=5+8*(n+1) ∨ k=6+8*(n+1) := by unfold n;omega
  rcases h with h|h|h|h|h|h <;> rw [h]
  · by_cases y : n=0
    · rw [y]; exact SameSeed9.start
    exact SameStep9.long _ (by omega)
  · by_cases y : n=0
    · rw [y]; exact SameSeed10.start
    exact SameStep10.long _ (by omega)
  · exact SameStep3.long _ (by omega)
  · exact SameStep4.long _ (by omega)
  · exact SameStep5.long _ (by omega)
  exact SameStep6.long _ (by omega)

theorem even_only_optima (hk : 3≤k) :
    Realized k (SingleAxis false) ↔ 5≤k ∧ k%8≠7 ∧ k%8≠0 := by
  constructor
  · rintro ⟨A,a,p⟩
    have h := p.1.min_order hk a
    have z : k≠4 := by rintro rfl;exact no_single_even_four a p
    exact ⟨by omega,preserve_exclusions hk a p.2⟩
  rintro ⟨u,v,w⟩
  rcases show k=5 ∨ k=6 ∨ 9≤k by omega with rfl|rfl|h
  · exact SameSeed5.start
  · exact SameSeed6.start
  exact long_even h v w

end Hex.Honey
