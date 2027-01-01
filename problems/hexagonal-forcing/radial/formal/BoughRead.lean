import BoughData

/-! Separate the only two ternary observations from the ungrouped table. Keep all specifications uniform over all linear tests. -/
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
def tern (h x y : ℕ) (t : Gauge) :=
  t {2+35*(x+y),2+(h-35*x),2+(h-35*y)}
def chargeRoot (h x y z : ℕ) (t : Gauge) :=
  36*t {2} + tern h x y t + tern h (x+y) z t + twin h (35*(x+z)) t +
    twin h (22+35*(x-1)) t + twin h (22+35*(y-1)) t +
    twin h (22+35*(x+y-1)) t + twin h (22+35*(z-1)) t +
    twin h (22+35*(x+z-1)) t

def Produced (n x y z : ℕ) (R : Multiset ℕ) :=
  ∃ B, Radial.Report B (degree n) (sheet (cells n) x y z R) (signature (cells n) x y z)

theorem produce {B : Finset Pt} {R : Multiset ℕ} (p : Optimal B (degree n))
    (s : 1≤n) (c : ∀ t, LinearPair t →
      value B [] t=chargeRoot (cells n) x y z t + ink (cells n) R t) :
    Produced n x y z R := by
  refine ⟨B,by unfold degree;omega,p,?_,?_⟩
  · intro m
    rw [c _ (unit_pair m)]
    simp only [sheet,frame,limb,binary,face,query_add,query_private,
      query_pair,query_triple,outline_query,chargeRoot,twin,tern,← add_assoc]
  intro r
  rw [c _ (three_pair r)]
  have v : signature (cells n) x y z=face (cells n) x y ::ₘ face (cells n) (x+y) z ::ₘ 0 :=
    rfl
  simp only [chargeRoot,tern,twin,ink_silent,silent_single,silent_pair,raw_triple,
    v,face,Multiset.count_cons,Multiset.count_zero,mul_zero,zero_add,add_zero]
  exact add_comm ..

end Forests
end Hex.Honey
