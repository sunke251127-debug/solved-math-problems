import BoughRead

/-! Matching two geometric realizations gives a conflict at the claimed complete histogram and complementary excess. -/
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
theorem paired {R : Multiset ℕ} (v : Shores.Five.Valid x y z) (e : n=total x y z)
    (s : Produced n x y z R) (t : Produced n x z y R) :
    AmbiguousRecord (degree n) (Shores.Five.trace (cells n) x y z)
      (sheet (cells n) x y z R) := by
  obtain ⟨A,a⟩ := s
  obtain ⟨B,b⟩ := t
  rw [← sheet_swap (cells n) x y z] at b
  obtain ⟨D,rfl,_⟩ := a.good.world
  obtain ⟨E,rfl,_⟩ := b.good.world
  refine ⟨D,E,a.opt,b.opt,a.agree b,?_,?_,a.sides⟩
  · rw [a.grouped,b.grouped]
    exact not_equal v (congrArg cells e)
  have m : Shores.Five.Fits n x y z := by
    unfold Shores.Five.Valid at v
    unfold total at e
    unfold Shores.Five.Fits
    omega
  have low : 1≤n := by unfold Shores.Five.Valid at v;unfold total at e;omega
  have ah : D.A.card=cells n := a.opt.2.2.2.trans (Shores.Five.area low)
  rw [← ah]
  exact trace_seen a.low a.opt m ah (by rw [ah];exact a.grouped)

end Forests
end Hex.Honey
