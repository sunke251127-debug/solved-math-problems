import GroveDecode

/-! The 22 and 27 residue classes on actual boards must be exact complements. Thus the small and large regions have the same size multiset. -/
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

theorem outside_count {Y : Multiset ℕ} (ok : ∀ a ∈ Y, 1≤a ∧ a≤n)
    (p : ¬(1≤j ∧ j≤n)) : Y.count j=0 :=
  Multiset.count_eq_zero.mpr fun m => p (ok _ m)

theorem Reading.params (p : Reading n x y z T U K) :
    0<x ∧ 0<y ∧ y<z ∧ 3*x+2*y+2*z=n := by
  exact ⟨p.valid.1,p.valid.2.1,p.valid.2.2,p.order.symm⟩

theorem Reading.unit_silent (p : Reading n x y z T U K) (b : 1≤j ∧ j≤n) :
    (Shores.Five.trace (cells n) x y z).count (unitWidth j)=0 ∧
    (Shores.Five.trace (cells n) x y z).count (gapWidth (cells n) j)=0 := by
  obtain ⟨s,u,v,f⟩ := p.params
  constructor <;> rw [Multiset.count_eq_zero] <;>
    simp only [Shores.Five.trace,Multiset.mem_cons,Multiset.notMem_zero,or_false] <;>
    simp only [gapWidth,unitWidth,cells] <;> omega

theorem Reading.same (p : Reading n x y z T U K) : K.map node=U := by
  have r := band_steps p.range_ok
  ext j
  by_cases y : 1≤j ∧ j≤n
  · obtain ⟨l,g⟩ := p.unit_silent y
    have m := p.signed (unitWidth j) (by unfold unitWidth;omega)
      (by unfold unitWidth cells;omega)
    rw [p.marked,← show gapWidth (cells n) j=cells n-unitWidth j from rfl,
      r.unit y,r.gap y,l,g] at m
    omega
  rw [outside_count r.1 y,outside_count r.2 y]

theorem Reading.mark (p : Reading n x y z T U K) (b : 1≤j ∧ j≤n) :
    T.count (unitWidth j)=U.count j := by
  rw [p.marked,(band_steps p.range_ok).unit b]

end Forests
end Hex.Honey
