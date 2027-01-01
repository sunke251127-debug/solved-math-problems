import TwigServe
import TwigCuts
import TwigOffer

/-! Promote independent child service to a new rooted arm, including the root size. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
open Twig
variable {Z X' Y' Z' : Finset Pt} {a b c : ℕ} {w : Limb}

theorem promote (p : Space g X Y Z)
    (h : Serves [⟨attach g g0,X⟩,⟨attach g g1,Y⟩,⟨attach g g2,Z⟩] m) :
    Offers ⟨g,packCells (head g) X Y Z⟩ m := by
  intro i l L r
  obtain ⟨u,v,w,t,s⟩ := (h i l L r).cut3
  generalize (↑L : Multiset ℕ) = R at t ⊢
  cases t with
  | cons h0 f =>
    cases f with
    | cons h1 q =>
      cases q with
      | cons h2 t =>
        cases t
        have q := Permit.step p h0 h1 h2
        rw [show 1+u+v+w=i by omega] at q
        rw [add_zero]
        exact q

end Radial
end Hex.Honey
