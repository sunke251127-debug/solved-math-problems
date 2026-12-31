import PointType
import TurnCarrier
import FirstTables
import MirrorMove

/-! The single cell has all twelve grid symmetries. The unique two-forcing seed has only four. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

open Grow

theorem carried_axes (m : Congruent A B) (e : TwoAxes A) : TwoAxes B :=
  ⟨m.take_half e.1,m.take_mirror e.2⟩

theorem first_type (p : Optimal A 1) : Has A 6 true := by
  obtain ⟨i,r,_⟩ := (catalogue1.2.2 _).mp p
  rcases (by decide : ∀ j : Fin 1, j=0) i with rfl
  have n : TwoAxes A := carried_axes r
    ⟨⟨⟨(0,0),3,false⟩,⟨rfl,rfl⟩,by decide +kernel⟩,⟨⟨(0,0),0,true⟩,rfl,by decide +kernel⟩⟩
  have t : Threefold A := r.take_third ⟨⟨(0,0),2,false⟩,⟨rfl,.inl rfl⟩,by decide +kernel⟩
  exact ⟨by rw [distinct_rotations,if_pos n.1,if_pos t],iff_of_true n.2 rfl⟩

theorem second_no_third : ¬Threefold best2_0.toFinset := by
  rintro ⟨g,⟨v,r⟩,e⟩
  have z : g.map (4,4)=(4,4) := bary_fixed (by decide +kernel) (by decide +kernel) e
  rcases r with r|r
  · have t : g.center=(12,0) := by
      simp [Pose.map,v,r,Chart.rot,Prod.ext_iff] at z ⊢
      omega
    have u : g=⟨(12,0),2,false⟩ := by
      cases g
      simp only [Pose.mk.injEq]
      exact ⟨t,r,v⟩
    subst g
    exact (by decide +kernel : best2_0.toFinset≠best2_0.toFinset.image
      (Pose.mk (12,0) 2 false).map) e
  have t : g.center=(0,12) := by
    simp [Pose.map,v,r,Chart.rot,Prod.ext_iff] at z ⊢
    omega
  have u : g=⟨(0,12),4,false⟩ := by
    cases g
    simp only [Pose.mk.injEq]
    exact ⟨t,r,v⟩
  subst g
  exact (by decide +kernel : best2_0.toFinset≠best2_0.toFinset.image
    (Pose.mk (0,12) 4 false).map) e

theorem second_type (p : Optimal A 2) : Has A 2 true := by
  obtain ⟨i,r,_⟩ := (catalogue2.2.2 _).mp p
  rcases (by decide : ∀ j : Fin 1, j=0) i with rfl
  have n : TwoAxes A := carried_axes r
    ⟨⟨⟨(8,8),3,false⟩,⟨rfl,rfl⟩,by decide +kernel⟩,⟨⟨(12,0),2,true⟩,rfl,by decide +kernel⟩⟩
  have t : ¬Threefold A := fun e => second_no_third (r.symm.take_third e)
  exact ⟨by rw [distinct_rotations,if_pos n.1,if_neg t],iff_of_true n.2 rfl⟩

end PointGroup

end Hex.Honey
