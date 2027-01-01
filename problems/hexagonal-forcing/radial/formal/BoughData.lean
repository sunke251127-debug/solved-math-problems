import FanMass
import TwigEffect
import RadialTrail

/-! Compute the complete table as the fixed five roots plus one pair of opposite pairs for each nonroot vertex. -/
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
def rings (h j : ℕ) :=
  Multiset.replicate 6 0 + binary h (35*j-13) + binary h (35*j)

def outline (h : ℕ) (R : Multiset ℕ) := (R.map (rings h)).sum

def sheet (h x y z : ℕ) (R : Multiset ℕ) :=
  Multiset.replicate 36 0 + frame h x y z + limb h x + limb h y +
    limb h (x+y) + limb h z + limb h (x+z) + outline h R

theorem outline_cons (h j : ℕ) (R : Multiset ℕ) :
    outline h (j ::ₘ R)=rings h j + outline h R := by
  rw [outline,Multiset.map_cons,Multiset.sum_cons]
  rfl

theorem outline_query (h m : ℕ) (R : Multiset ℕ) :
    query m (outline h R)=ink h R (unitHit m) := by
  induction R using Multiset.induction_on with
  | empty => simp [outline,ink,query]
  | @cons j R ih =>
    rw [outline_cons,ink_cons,query_add,ih,rings,query_add,query_add,query_private]
    rfl

theorem ink_silent (h : ℕ) (R r : Multiset ℕ) :
    ink h R (Radial.three r)=0 := by
  induction R using Multiset.induction_on with
  | empty => simp [ink]
  | @cons j R ih =>
    simp only [ink_cons,contribution,twin,silent_single,silent_pair,mul_zero,add_zero,ih]

theorem sheet_swap (h x y z : ℕ) (R : Multiset ℕ) :
    sheet h x y z R=sheet h x z y R := by
  unfold sheet
  rw [frame_swap]
  ac_rfl

end Forests
end Hex.Honey
