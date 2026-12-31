import SymPorts
import FiveClasses

/-! At twelve every symmetric minimizer belongs to the star or has an exceptional eight-port region in the middle. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open World
variable {s : Kind12}

theorem Class12.symmetric (v : Class12 s A) (x : ¬Asymmetric A) :
    s=.star4 ∨ s=.middle8 := by
  obtain ⟨a,D,rfl,i,w⟩ := v
  obtain ⟨e,h⟩ := D.even_ports (n:=2) (by decide) a w.gap x
  have h₁ : (D.figures i).q=s.code.1 := (congrArg Prod.fst w.code).symm
  have h₂ : (D.joint i).card=s.code.2 := (congrArg Prod.snd w.code).symm
  rw [h₁] at h
  rw [h₂] at e
  cases s <;> simp [Kind12.code] at h e ⊢

theorem Class12.rigid (v : Class12 s A)
    (b : s=.path6 ∨ s=.fork6 ∨ s=.end8) : Asymmetric A := by
  by_contra x
  have := v.symmetric x
  cases s <;> simp_all

end Hex.Honey
