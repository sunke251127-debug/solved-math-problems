import RadialAtlas

/-! Compute the reduced record from the grouped multiset alone. Every term is the positive part of one complementary difference. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}

variable {U V : Multiset ℕ} {r : ℕ}

def residue (h : ℕ) (F : Multiset (Multiset ℕ)) (m : ℕ) :=
  if 0<m ∧ m<h then F.sum.count m-F.sum.count (h-m) else 0

noncomputable def projectRecord (k : ℕ) (F : Multiset (Multiset ℕ)) : Multiset ℕ :=
  ∑ m ∈ range (H k), Multiset.replicate (residue (H k) F m) m

theorem project_count (k : ℕ) (F : Multiset (Multiset ℕ)) (m : ℕ) :
    (projectRecord k F).count m=residue (H k) F m := by
  trans ∑ i ∈ range (H k), (Multiset.replicate (residue (H k) F i) i).count m
  · unfold projectRecord
    exact Multiset.count_sum
  by_cases q : m<H k
  · rw [sum_eq_single_of_mem m (mem_range.mpr q)]
    · simp
    intro u _ n
    exact Multiset.count_eq_zero.mpr (fun a => n (Multiset.eq_of_mem_replicate a).symm)
  rw [sum_eq_zero]
  · simp [residue,q]
  intro u t
  have h := mem_range.mp t
  apply Multiset.count_eq_zero.mpr
  intro e
  have := Multiset.eq_of_mem_replicate e
  omega

theorem see_project (d : 3≤k) (a : Optimal D.A k) :
    Seen D.A (projectRecord k D.forkSizes) := by
  intro m
  rw [project_count,residue,← a.2.2.2,← show D.peaks=D.forkSizes.sum by rfl,Shores.Delta.excess]
  split
  · next b =>
    have h := D.peaks_echo d a m b.1 b.2
    omega
  rfl

theorem recorded_iff (d : 3≤k) :
    Recorded k Z F ↔ Occurs k F ∧ projectRecord k F=Z := by
  constructor
  · rintro ⟨D,a,z,rfl⟩
    exact ⟨⟨D,a,rfl⟩,(see_project d a).unique z⟩
  rintro ⟨⟨D,a,rfl⟩,rfl⟩
  exact ⟨D,a,see_project d a,rfl⟩

end Radial
end Hex.Honey
