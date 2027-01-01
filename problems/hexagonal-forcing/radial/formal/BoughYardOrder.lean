import BoughYardRealize
import BoughMenu
import TwigFour
import TwigServeFive

/-! Realize every independent selection in the five bounded menu groups. -/
namespace Hex.Honey.Forests.Yard
open Radial Radial.RookYard Shores.Five
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4800000


theorem group0 : Serves [bay0] 2 :=
  serves2 (offers1 g0)

theorem group1 : Serves [bay1,bay2] 3 :=
  serves3 (offers2 g1 1 0 0 (by decide)) (offers1 g2)

theorem group2 : Serves [bay3,bay4,bay5] 4 :=
  serves4 (offers3 g3 1 0 (by decide)) (offers1 g4) (offers1 g5)

theorem group3 : Serves [bay6,bay7] 3 :=
  serves3 (offers2 g6 1 0 0 (by decide)) (offers1 g7)

theorem group4 : Serves [bay8,bay9,bay10] 4 :=
  serves4 (offers3 g8 0 1 (by decide)) (offers1 g9) (offers1 g10)

theorem supports {n x y z : ℕ} (h0 : x≤2) (h1 : y≤3) (h2 : (x+y)≤4) (h3 : z≤3) (h4 : (x+z)≤4)
    (f : n=total x y z) : Provides n x y z := by
  intro A0 p0 A1 p1 A2 p2 A3 p3 A4 p4
  obtain ⟨u0,r0,e0⟩ := (group0 _ h0 _ p0).cut1
  obtain ⟨u1,u2,r1,e1⟩ := (group1 _ h1 _ p1).cut2
  obtain ⟨u3,u4,u5,r2,e2⟩ := (group2 _ h2 _ p2).cut3
  obtain ⟨u6,u7,r3,e3⟩ := (group3 _ h3 _ p3).cut2
  obtain ⟨u8,u9,u10,r4,e4⟩ := (group4 _ h4 _ p4).cut3
  have w : Request lots [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10] ((↑A0 : Multiset ℕ)+((↑A1 : Multiset ℕ)+((↑A2 : Multiset ℕ)+((↑A3 : Multiset ℕ)+↑A4)))) :=
    r0.append (r1.append (r2.append (r3.append (r4))))
  exact produce_here w e0 e1 e2 e3 e4 f

end Hex.Honey.Forests.Yard
