import BoughPair
import CombProduce

/-! Two geometrically separated realizations, with all five trees chosen independently. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {a b c d e : ℕ} {A B C U W : Multiset ℕ}

theorem paired_combs (v : Shores.Five.Valid x y z) (f : n=total x y z)
    (ha : Train 1 a A) (hb : Train 1 b B) (hc : Train 1 c C)
    (hd : Train 1 d U) (he : Train 1 e W)
    (m : a+1=x) (l : b+1=y) (o : c+1=x+y) (p : d+1=z) (q : e+1=x+z) :
    AmbiguousRecord (degree n) (Shores.Five.trace (cells n) x y z)
      (sheet (cells n) x y z (A+(B+(C+(U+W))))) := by
  refine paired v f (five_combs ha hb hc hd he m l o p q f) ?_
  rw [show A+(B+(C+(U+W)))=A+(U+(W+(B+C))) by ac_rfl]
  exact five_combs ha hd he hb hc m p q l o (by unfold total at *;omega)

theorem common_combs (v : Shores.Five.Valid x y z) (f : n=total x y z)
    (ha : Train 1 (x-1) A) (hb : Train 1 (y-1) B) (hc : Train 1 (x+y-1) C)
    (hd : Train 1 (z-1) U) (he : Train 1 (x+z-1) W) :
    AmbiguousRecord (degree n) (Shores.Five.trace (cells n) x y z)
      (sheet (cells n) x y z (A+(B+(C+(U+W))))) := by
  refine paired_combs v f ha hb hc hd he ?_ ?_ ?_ ?_ ?_ <;>
    unfold Shores.Five.Valid at v <;> omega

end Forests
end Hex.Honey
