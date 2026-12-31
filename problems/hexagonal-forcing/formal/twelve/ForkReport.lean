import ForkData
import SymTwelve
import DirectDouble

/-! The three-exit case is asymmetric, so each full class yields two oriented classes. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


namespace Fork12

theorem count_iff (n : ℕ) : CountsClasses (Class12 .fork6) n ↔ n=32110 :=
  ⟨fun t => t.unique count,fun e => e.symm ▸ count⟩

theorem oriented : DirectCount (Class12 .fork6) 64220 :=
  count.doubled (fun e x => e.class12 x) (fun _ x => (x.rigid (.inr (.inl rfl))).no_flip)

theorem asymmetric : CountsClasses (fun A => Class12 .fork6 A ∧ Asymmetric A) 32110 := by
  have z : (fun A => Class12 .fork6 A ∧ Asymmetric A)=Class12 .fork6 := by
    funext A
    exact propext ⟨And.left,fun x => ⟨x,x.rigid (.inr (.inl rfl))⟩⟩
  rw [z]
  exact count

end Fork12

end Hex.Honey.Grow
