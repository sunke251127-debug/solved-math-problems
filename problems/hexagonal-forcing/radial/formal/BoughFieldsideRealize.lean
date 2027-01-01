import BoughFieldsidePress
import RookFieldsideGrid

/-! The code below depends on the checked simultaneous clearance of the reservations. -/
namespace Hex.Honey.Forests.Fieldside
open Finset World Grow.Rooms Shores Harbors Shores.Five Radial Radial.RookFieldside
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

variable {n x y z u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : ℕ} {R : Multiset ℕ}

theorem produce_here (m : Request lots [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12] R)
    (a : u0+u1+1=x) (b : u2+u3+u4+1=y)
    (c : u6+u7+u8+u9+1=(x+y)) (d : u5+1=z) (e : u10+u11+u12+1=(x+z)) (f : n=total x y z) :
    Produced n x y z R := by
  obtain ⟨B,p,r⟩ := m.perform grid parked
  have g := f
  unfold total at g
  have h : 189+35*([u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12] : List ℕ).sum=cells n := by
    simp only [List.sum_cons,List.sum_nil,cells]
    omega
  have k : 22+4*([u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12] : List ℕ).sum=degree n := by
    simp only [List.sum_cons,List.sum_nil,degree]
    omega
  rw [k] at p
  refine produce p (by omega) ?_
  intro t lt
  have u := r t lt
  rw [show base.toFinset.card=189 by rw [parked.size,formula];decide,
    h,show lots.map Bay.port=places from rfl,show [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12].length=13 from rfl,
    calibration a b c d e f] at u
  omega

end Hex.Honey.Forests.Fieldside
