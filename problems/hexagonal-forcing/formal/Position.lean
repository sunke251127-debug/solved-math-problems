import PayAtMark
import AllJoint

/-! The spectrum identifies the distance in the path of regions.
The conclusion holds for each matching used to construct the path. -/
namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {k n i j : ℕ} {A B : Finset Pt}

theorem low_inj (u : i≤n/2) (v : j≤n/2) (e : Charge.low n i=Charge.low n j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((low_descends h v).ne e.symm).elim
  · exact h
  exact ((low_descends h u).ne e).elim

theorem pattern_inj (p : 0<n) (u : i≤n/2) (v : j≤n/2)
    (e : pattern n i=pattern n j) : i=j :=
  low_inj u v ((low_at p u).symm.trans ((congrFun e _).trans (low_at p v)))

theorem extra_spectrum (p : 0<n) (a : JointOptimal A (4*n+4)) :
    ∃! j, j≤n/2 ∧ frequency A=pattern n j := by
  obtain ⟨M,m⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,m⟩
  obtain ⟨r,g,_⟩ := D.unique_gap a.1
  have q := (D.joint_extra p a.1 g).mp a
  obtain ⟨i,h⟩ := D.orient_mark p a.1 g q
  obtain ⟨v,e⟩ := D.law_at_mark p a.1 g q h
  exact ⟨i,⟨v,e⟩,fun j b => pattern_inj p b.1 v (b.2.symm.trans e)⟩

theorem extra_bins_iff (p : 0<n) (a : Optimal A (4*n+4)) :
    JointOptimal A (4*n+4) ↔ ∃ j≤n/2, frequency A=pattern n j := by
  refine ⟨fun w => (extra_spectrum p w).exists,?_⟩
  rintro ⟨j,u,e⟩
  obtain ⟨B,b,g⟩ := example_at p u
  obtain ⟨M,m⟩ := a.2.1
  obtain ⟨N,l⟩ := b.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  let E : World := ⟨B,N,flat_iff_holeFree.mpr b.1.1,l⟩
  exact ⟨a,(match_mass D E (congrFun (e.trans g.symm))).trans b.2⟩

theorem extra_low_iff (p : 0<n) (a : JointOptimal A (4*n+4)) (b : JointOptimal B (4*n+4)) :
    frequency A=frequency B ↔ frequency A (4*n+4)=frequency B (4*n+4) := by
  obtain ⟨i,⟨u,e⟩,_⟩ := extra_spectrum p a
  obtain ⟨j,⟨v,f⟩,_⟩ := extra_spectrum p b
  rw [e,f,low_at p u,low_at p v]
  exact ⟨fun h => congrArg _ (pattern_inj p u v h),fun h => congrArg _ (low_inj u v h)⟩

theorem extra_interval (p : 0<n) (a : JointOptimal A (4*n+4)) :
    frequency A (9*n+7)=2*4^n ∧ ∀ j, 0<frequency A j ↔ 4*n+4≤j ∧ j≤9*n+7 := by
  obtain ⟨i,⟨u,e⟩,_⟩ := extra_spectrum p a
  rw [e,pattern]
  have w := (record_extreme (n-1-i) i).2
  have y := record_support (n-1-i) i
  rw [height,show n-1-i+1+i=n by omega,show 4*n+4+(3+5*n)=9*n+7 by omega] at w y
  exact ⟨w,y⟩

namespace World
variable (D : World) {r : D.Area}

theorem recover_position (p : 0<n) (a : JointOptimal D.A (4*n+4)) (g : D.gap r=1) :
    D.NearPosition r n j ↔ j≤n/2 ∧ frequency D.A (4*n+4)=Charge.low n j := by
  have q := (D.joint_extra p a.1 g).mp a
  constructor
  · intro z
    obtain ⟨u,e⟩ := D.law_at_mark p a.1 g q z
    exact ⟨u,(congrFun e _).trans (low_at p u)⟩
  rintro ⟨u,e⟩
  obtain ⟨i,h⟩ := D.orient_mark p a.1 g q
  obtain ⟨v,b⟩ := D.law_at_mark p a.1 g q h
  rw [b,low_at p v] at e
  exact low_inj v u e ▸ h

end World
end Hex.Honey
