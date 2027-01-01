import FanRead

/-! Every admissible choice of four root splits produces a genuine pair with the same full histogram and different trivalent records. -/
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
theorem branched (b c d e f g u v : ℕ) (r : Shores.Five.Valid x y z)
    (l : b+f+1=y) (o : c+g+1=x+y) (p : d+u+1=z) (q : e+v+1=x+z)
    (s : k=degree (total x y z)) (w : h=H k) :
    AmbiguousRecord k (Shores.Five.trace h x y z) (record h x y z b c d e f g u v) := by
  obtain ⟨a,i,j⟩ := r
  have low : 1≤total x y z := by unfold total;omega
  have t : h=cells (total x y z) := w.trans ((congrArg H s).trans (Shores.Five.area low))
  obtain ⟨A,aa⟩ := draw b c d e f g u v a l o p q s t
  obtain ⟨B,bb⟩ := draw d e b c u v f g a p q l o
    (s.trans (congrArg degree flip_total)) (t.trans (congrArg cells flip_total))
  rw [← record_swap h x y z] at bb
  obtain ⟨D,rfl,_⟩ := aa.good.world
  obtain ⟨E,rfl,_⟩ := bb.good.world
  refine ⟨D,E,aa.opt,bb.opt,aa.agree bb,?_,?_,aa.sides⟩
  · rw [aa.grouped,bb.grouped]
    exact not_equal ⟨a,i,j⟩ t
  have m : Shores.Five.Fits (total x y z) x y z := by
    unfold Shores.Five.Fits total
    omega
  have ah : D.A.card=h := aa.opt.2.2.2.trans w.symm
  rw [← ah]
  exact trace_seen aa.low aa.opt m (ah.trans t) (by rw [ah];exact aa.grouped)

end Forests
end Hex.Honey
