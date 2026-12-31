import Endpoints
import BoxTail

/-! Projection ranges under a shift, the socket exchange, and the two maps that pair our arms. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace RangeProof
variable {a b c d e f r s t u v w : ℤ} {p q : Pt → ℤ}
open FourArms ThreeArms

theorem Bounds.translate (m : Bounds A a b c d e f) (x : Pt) :
    Bounds (rise x A) (x.1+a) (x.1+b) (x.2+c) (x.2+d)
      (x.1+x.2+e) (x.1+x.2+f) := by
  refine ⟨m.1.add (fun _ => rfl),m.2.1.add (fun _ => rfl),m.2.2.add ?_⟩
  intro y
  change x.1+y.1+(x.2+y.2)=x.1+x.2+(y.1+y.2)
  omega

theorem Bounds.socket_map (m : Bounds A a b c d e f) (x y : ℤ) :
    Bounds (A.image (putPose x y).map) (x-1+c) (x-1+d) (y-1+a) (y-1+b)
      (x+y-2+e) (x+y-2+f) := by
  refine ⟨m.2.1.add (fun _ => rfl),m.1.add (fun _ => rfl),m.2.2.add ?_⟩
  intro p
  simp only [put_xy,SumXY]
  omega

theorem Bounds.mirror (m : Bounds A a b c d e f) :
    Bounds (left A) (4-b) (4-a) (-2+e) (-2+f) (2+c) (2+d) := by
  unfold left
  refine ⟨m.1.sub ?_,m.2.2.add ?_,m.2.1.add ?_⟩
  all_goals intro p; simp only [left_xy,SumXY] <;> omega

theorem Bounds.flip (m : Bounds A a b c d e f) (z : ℤ) :
    Bounds (FourArms.half z A) (4-b) (4-a) (z-d) (z-c) (4+z-f) (4+z-e) := by
  unfold FourArms.half
  refine ⟨m.1.sub ?_,m.2.1.sub ?_,m.2.2.sub ?_⟩
  all_goals intro p; simp only [half_xy,SumXY] <;> omega

end RangeProof

end Hex.Honey
