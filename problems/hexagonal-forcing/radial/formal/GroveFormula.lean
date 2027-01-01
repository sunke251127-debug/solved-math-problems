import GroveZero

/-! The shifted one-sided size distribution plus three explicit corrections is a union of opposite pairs, a fixed central value and the empty slots. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

def complete (n x y z : ℕ) (U : Multiset ℕ) :=
  columns (cells n) (Multiset.replicate (6*n+6) 0+{x+y+z}+U) U U

theorem Reading.table (p : Reading n x y z T U K) :
    T+(extras x y z).map times=complete n x y z U := by
  rw [p.marked,p.same,complete,← p.fill,columns,columns,Multiset.map_add]
  ac_rfl

theorem Reading.same_table {P : Rows} (p : Reading n x y z T U K)
    (q : Reading n x y z M L P) : T=M ↔ U=L := by
  constructor
  · intro e
    ext j
    by_cases b : 1≤j ∧ j≤n
    · rw [← p.mark b,e,q.mark b]
    rw [outside_count (band_steps p.range_ok).1 b,outside_count (band_steps q.range_ok).1 b]
  intro e
  exact add_right_cancel (p.table.trans ((congrArg (complete n x y z) e).trans q.table.symm))

theorem normalized (p : AmbiguousRecord (degree n) (Shores.Five.trace (cells n) x y z) T)
    (v : Shores.Five.Valid x y z) (r : n=total x y z) :
    ∃ U K, Reading n x y z T U K := by
  obtain ⟨a,b,c,d,U,K,s,e,h⟩ := describe (by unfold degree;omega) p
  have f : a=n := by unfold degree at s;omega
  subst a
  obtain ⟨rfl,rfl,rfl⟩ := Shores.Five.recovered v h.valid (r.symm.trans h.order)
    (congrArg cells r) e
  exact ⟨U,K,h⟩

end Forests
end Hex.Honey
