import CinderSorted

/-! Each candidate trace has a unique sorted triple, including all equality cases. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

theorem trace_front (h x y z : ℕ) : trace h x y z=trace h y x z := by
  unfold trace
  rw [show x+y+z=y+x+z by omega,Multiset.cons_swap (h-35*y) (h-35*x)]

theorem sorted_exists (p : Fits n x y z) :
    ∃ a b c, SortedFit n a b c ∧ trace h x y z=trace h a b c := by
  unfold Fits at p
  unfold SortedFit
  rcases le_total x y with l|l
  · rcases le_total y z with q|q
    · exact ⟨x,y,z,by omega,rfl⟩
    rcases le_total x z with o|o
    · exact ⟨x,z,y,by omega,(trace_same _ _ _ _).symm⟩
    exact ⟨z,x,y,by omega,(trace_same h x y z).symm.trans (trace_front h x z y)⟩
  rcases le_total x z with q|q
  · exact ⟨y,x,z,by omega,trace_front ..⟩
  rcases le_total y z with o|o
  · exact ⟨y,z,x,by omega,(trace_front h x y z).trans (trace_same h y x z).symm⟩
  exact ⟨z,y,x,by omega,(trace_front h x y z).trans
    ((trace_same h y x z).symm.trans (trace_front h y z x))⟩

theorem between (p : SortedFit n x y z) (r : u≤n)
    (g : cells n-35*u ∈ trace (cells n) x y z) : x≤u ∧ u≤z := by
  unfold SortedFit at p
  simp [trace,cells] at g
  omega

theorem sorted_ext (p : SortedFit n x y z) (q : SortedFit n u v w)
    (e : trace (cells n) x y z=trace (cells n) u v w) : x=u ∧ y=v ∧ z=w := by
  have t := visible p.real q.real rfl e
  have a : cells n-35*x ∈ trace (cells n) u v w := by rw [← e];simp [trace]
  have b : cells n-35*z ∈ trace (cells n) u v w := by rw [← e];simp [trace]
  have c : cells n-35*u ∈ trace (cells n) x y z := by rw [e];simp [trace]
  have d : cells n-35*w ∈ trace (cells n) x y z := by rw [e];simp [trace]
  have ax := between q (by unfold SortedFit at p;omega) a
  have az := between q (by unfold SortedFit at p;omega) b
  have au := between p (by unfold SortedFit at q;omega) c
  have aw := between p (by unfold SortedFit at q;omega) d
  omega

end Shores.Five
end Hex.Honey
