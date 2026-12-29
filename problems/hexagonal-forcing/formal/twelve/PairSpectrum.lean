import PairStop
import BoxBase2
import BoxBase3
import BoxSide3
import BoxBase4
import BoxSide4
import BoxBase5
import BoxBase6

/-! The precise order spectrum for a half-turn accompanied by a reflection. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow FourArms

theorem two_axes_optima (hk : 3≤k) :
    (∃ A, Optimal A k ∧ TwoAxes A) ↔
      k%16=2 ∨ k%16=3 ∨ k%16=4 ∨ k%16=5 ∨ k%16=6 ∨ k%16=13 ∨ k%16=14 := by
  constructor
  · rintro ⟨A,a,s⟩
    exact World.two_axes_order hk a s
  intro u
  rcases u with t|t|t|t|t|t|t
  · have m := BoxBase2.center.long (n:=k/16) (by omega) (by decide)
    rw [show 2+16*(k/16)=k by omega] at m
    exact m
  · rw [show k=3+16*(k/16) by omega]
    exact BoxBase3.all _
  · rw [show k=4+16*(k/16) by omega]
    exact BoxBase4.all _
  · rw [show k=5+16*(k/16) by omega]
    exact BoxBase5.all _
  · rw [show k=6+16*(k/16) by omega]
    exact BoxBase6.all _
  · rw [show k=3+10+16*(k/16) by omega]
    exact BoxSide3.all _
  rw [show k=4+10+16*(k/16) by omega]
  exact BoxSide4.all _

end Hex.Honey
