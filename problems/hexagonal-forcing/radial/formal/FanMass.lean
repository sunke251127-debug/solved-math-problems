import RadialSwap

/-! The two branching diagrams with nine rays. The central measurements form a common frame, and the lengths of the eight adjustable paths form a separate multiset. -/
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
def limb (h w : ℕ) := binary h (22+35*(w-1))
def traceList (h : ℕ) (L : List ℕ) := (L.map (trail h)).sum

def fringe (h x y z : ℕ) :=
  Multiset.replicate 27 0 + frame h x y z +
  limb h x + limb h y + limb h (x+y) + limb h z + limb h (x+z) + trail h (x-1)

def record (h x y z b c d e f g u v : ℕ) :=
  fringe h x y z + traceList h [b,c,d,e,f,g,u,v]

theorem fringe_swap (h x y z : ℕ) :
    fringe h x y z=fringe h x z y := by
  unfold fringe
  rw [frame_swap]
  ac_rfl

theorem record_swap (h x y z b c d e f g u v : ℕ) :
    record h x y z b c d e f g u v=record h x z y d e b c u v f g := by
  rw [record,record,fringe_swap]
  simp only [traceList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  ac_rfl

def AmbiguousRecord (k : ℕ) (Z T : Multiset ℕ) :=
  ∃ D E : World, Optimal D.A k ∧ Optimal E.A k ∧ SameSizes D E ∧
    D.forkSizes ≠ E.forkSizes ∧ Seen D.A Z ∧
    ∀ m, (Shores.read D.A m).card=query m T

theorem AmbiguousRecord.conflict (p : AmbiguousRecord k Z T) : Conflict k Z := by
  obtain ⟨D,E,a,b,c,d,e,_⟩ := p
  exact ⟨D,E,a,b,c,d,e⟩

end Forests
end Hex.Honey
