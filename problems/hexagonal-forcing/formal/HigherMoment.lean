import Inertia

/-! Sixth central moment. Distinct exact values are sufficient to
separate representatives. The converse is never used. -/
namespace Hex.Honey
open Finset
variable {A S : Finset Pt} {x y : Pt}

def baryVector (A : Finset Pt) (p : Pt) := A.card • p - ∑ q ∈ A, q

def moment6 (A : Finset Pt) : ℤ := ∑ p ∈ A, radius2 (baryVector A p)^3

namespace Pose
variable (g : Pose)
theorem diff_translate (p q : Pt) : g.map (p-q) - g.map 0=g.map p-g.map q := by
  simp only [map,add_sub_add_left_eq_sub]
  cases g.mirror <;> simp only [Bool.false_eq_true,if_false,if_true]
  · have t := Chart.rot_plus g.turn (p-q) q
    rw [sub_add_cancel] at t
    have r := Chart.rot_plus g.turn 0 0
    rw [zero_add] at r
    rw [(add_eq_right.mp r.symm),sub_zero,eq_sub_iff_add_eq]
    exact t.symm
  change Chart.rot g.turn ((p.2,p.1)-(q.2,q.1)) - Chart.rot g.turn 0 = _
  have t := Chart.rot_plus g.turn ((p.2,p.1)-(q.2,q.1)) (q.2,q.1)
  rw [sub_add_cancel] at t
  have r := Chart.rot_plus g.turn 0 0
  rw [zero_add] at r
  rw [(add_eq_right.mp r.symm),sub_zero,eq_sub_iff_add_eq]
  exact t.symm

def linearPart (g : Pose) : Pt →+ Pt where
  toFun p := g.map p-g.map 0
  map_zero' := sub_self _
  map_add' p q := by
    have t := g.diff_translate (p+q) q
    rw [add_sub_cancel_right] at t
    rw [t,sub_add_sub_cancel]

theorem bary (A : Finset Pt) (p : Pt) :
    baryVector (A.image g.map) (g.map p)=g.linearPart (baryVector A p) := by
  have r (S : Finset Pt) (x : Pt) : baryVector S x=∑ y ∈ S, (x-y) := by
    rw [sum_sub_distrib,sum_const,baryVector]
  rw [r,r,map_sum,sum_image g.injective.injOn]
  exact sum_congr rfl (fun q _ => (g.diff_translate p q).symm)

theorem moment (A : Finset Pt) : moment6 (A.image g.map)=moment6 A := by
  rw [moment6,moment6,sum_image g.injective.injOn]
  refine sum_congr rfl fun p _ => ?_
  rw [g.bary]
  exact congrArg (· ^ (3:ℕ)) ((g.distance (baryVector A p) 0).trans (by rw [sub_zero]))
end Pose

theorem Congruent.moment (h : Congruent A S) : moment6 A=moment6 S := by
  obtain ⟨g,rfl⟩ := pose_iff.mp h
  exact (g.moment A).symm

end Hex.Honey
