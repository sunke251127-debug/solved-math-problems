import CinderForm
import FiveIndex

/-! A cancellation in the two triples has the stated signed trace. This argument uses the actual width multiset, so each repeated value contributes independently. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}

theorem trace_clear (p : Shores.Five.Fits n x y z) (e : h=cells n) :
    Shores.Delta.Clear h (Shores.Five.trace h x y z) := by
  unfold Shores.Five.Fits at p
  unfold cells at e
  unfold Shores.Delta.Clear Shores.Five.trace
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false]
  constructor
  · intro a m
    omega
  intro a m b r
  omega

theorem trace_seen (d : 3≤k) (o : Optimal D.A k) (p : Shores.Five.Fits n x y z)
    (e : D.A.card=cells n) (g : D.forkSizes=signature D.A.card x y z) :
    Seen D.A (Shores.Five.trace D.A.card x y z) := by
  have a := D.peaks_echo d o
  rw [show D.peaks=D.forkSizes.sum by rfl,g,signature,Multiset.sum_cons,
    Multiset.sum_singleton] at a
  let h := D.A.card
  let U : Multiset ℕ := {h-35*x,h-35*y}
  let V : Multiset ℕ := {35*(x+y+z),h-35*z}
  have s : face h (x+y) z=(h-35*(x+y)) ::ₘ V := by
    exact Multiset.cons_swap (35*(x+y+z)) (h-35*(x+y)) ({h-35*z} : Multiset ℕ)
  change Echo D.A (face h x y+face h (x+y) z) at a
  rw [s] at a
  change Echo D.A ((35*(x+y) ::ₘ U) + ((h-35*(x+y)) ::ₘ V)) at a
  have u : 35*(x+y)+(h-35*(x+y))=D.A.card := by
    unfold Shores.Five.Fits at p
    unfold cells at e
    unfold h
    omega
  have t : U+V=Shores.Five.trace D.A.card x y z := by
    rw [add_comm]
    change (35*(x+y+z)) ::ₘ (h-35*z) ::ₘ (h-35*x) ::ₘ (h-35*y) ::ₘ 0=_
    exact congrArg (Multiset.cons _) (congrArg (Multiset.cons _) (Multiset.cons_swap _ _ _))
  have f := a.cancel u
  rw [t] at f
  exact f.reveal (trace_clear p e)

end Radial
end Hex.Honey
