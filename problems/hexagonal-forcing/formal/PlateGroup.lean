import PlateJoin
import KeySplit

/-! Independent certificates record the two orientations of a pair
and one integer invariant for every class. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ} {S T Z : Stock} {v : List ℤ}
variable {P Q : Stock} {u : List ℤ}

structure PlateGroup (k c n : ℕ) (P Q : Stock) (S : Stock) (v : List ℤ) : Prop where
  valid : IdentifiesList S v k
  upper : Less c S
  size : v.length=n
  joins : ∀ p : Seat, p=postB ∨ p=postC → JoinsAt S hubCells postA p P Q

theorem plate_group (l : IdentifiesList S v k) (r : IdentifiesList T u k)
    (x : Less c S) (y : Less c T) (z : (v++u).length=n)
    (a : JoinsAt S hubCells postA postB P Q) (b : JoinsAt T hubCells postA postC P Q) :
    PlateGroup k c n P Q (S++T) (v++u) :=
  ⟨l.add r,x.add y,z,JoinsAt.pair a b⟩

end Hex.Honey.Grow
