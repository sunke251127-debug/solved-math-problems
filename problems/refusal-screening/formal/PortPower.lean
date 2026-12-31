import Mathlib.Data.Fintype.BigOperators
import PortTensor
import PortGame
import Mathlib.Tactic.Abel

namespace Screening.Ports
open Finset
variable {A B I : Type}

/-- The usual progression-free origin of a matching system.
The condition on x,y,z is stated in the ambient additive group. -/
def fromAP [AddCommGroup A] (f : B → A) (inj : Function.Injective f)
    (ap : ∀ x y z, f x + f y = f z + f z → x=z ∧ y=z) : Scheme A B where
  u e := e.1 + f e.2
  v e := e.1 - f e.2
  iu k := by
    intro x y h
    exact inj (add_left_cancel h)
  iv k := by
    intro x y h
    exact inj (sub_right_inj.mp h)
  induced e k i j x y := by
    change e.1 + f e.2 = k + f i at x
    change e.1 - f e.2 = k - f j at y
    have eq : f i + f j = f e.2 + f e.2 := by
      calc
        _ = (k+f i) - (k-f j) := by abel
        _ = (e.1+f e.2) - (e.1-f e.2) := by rw [x,y]
        _ = _ := by abel
    obtain ⟨a,b⟩ := ap i j e.2 eq
    have c : e.1 = k := by rw [a] at x; exact add_right_cancel x
    exact ⟨Prod.ext c a.symm,a.trans b.symm⟩

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I]

theorem numbers (g : Scheme A B) (I : Type) [Fintype I] [DecidableEq I]
    {Q Q' : Finset ((I → A) × ((I → A) × (I → B)))}
    (h : Safe (small (I → A)) (large (tensor g I) (base A I)) Q Q') :
    (Fintype.card A ^ Fintype.card I)^2 * Fintype.card B ^ Fintype.card I ≤
      Q.card+Q'.card := by
  simpa only [Fintype.card_fun] using cubic (tensor g I) (base A I) h

theorem numbers2 (g : Scheme A B) (I : Type) [Fintype I] [DecidableEq I]
    {Q Q' : Finset (((I → A) × (I → B)) × ((I → A) × (I → B)))}
    (h : Safe (large (tensor (swap g) I) (base A I))
      (large (tensor g I) (base A I)) Q Q') :
    ((Fintype.card A ^ Fintype.card I) * (Fintype.card B ^ Fintype.card I))^2 ≤
      Q.card+Q'.card := by
  simpa only [Fintype.card_fun] using quartic (tensor (swap g) I) (tensor g I) (base A I) h

end Screening.Ports
