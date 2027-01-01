import BoughCourtOrder
import BoughSelect

/-! The same base accepts the selected larger root profiles. -/
namespace Hex.Honey.Forests.Court
open Radial Radial.RookCourt Shores.Five
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4800000


theorem extra0 : Supplies [bay0,bay1] 3 :=
  (serves3 (offers2 g0 1 0 0 (by decide)) (offers1 g1)).reduceMenu

theorem extra1 : Supplies [bay2] 2 :=
  (serves2 (offers1 g2)).reduceMenu

theorem extra2 : Supplies [bay3,bay4,bay5] 5 :=
  bonus3 (offers3 g3 1 0 (by decide)) (offers1 g4) (offers1 g5)

theorem extra3 : Supplies [bay6,bay7,bay8] 5 :=
  bonus3 (offers3 g6 1 0 (by decide)) (offers1 g7) (offers1 g8)

theorem extra4 : Supplies [bay9,bay10,bay11,bay12] 6 :=
  bonus4 (offers4 g9) (offers2 g10 1 0 0 (by decide)) (offers1 g11) (offers1 g12)

theorem extends_to {n x y z : ℕ} (h0 : x≤3) (h1 : y≤2) (h2 : (x+y)≤5) (h3 : z≤5) (h4 : (x+z)≤6)
    (f : n=total x y z) : Alternative n x y z := by
  intro A0 p0 A1 p1 A2 p2 A3 p3 A4 p4
  obtain ⟨u0,u1,r0,e0⟩ := (extra0 _ h0 _ p0).cut2
  obtain ⟨u2,r1,e1⟩ := (extra1 _ h1 _ p1).cut1
  obtain ⟨u3,u4,u5,r2,e2⟩ := (extra2 _ h2 _ p2).cut3
  obtain ⟨u6,u7,u8,r3,e3⟩ := (extra3 _ h3 _ p3).cut3
  obtain ⟨u9,u10,u11,u12,r4,e4⟩ := (extra4 _ h4 _ p4).cut4
  have w : Request lots [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12] ((↑A0 : Multiset ℕ)+((↑A1 : Multiset ℕ)+((↑A2 : Multiset ℕ)+((↑A3 : Multiset ℕ)+↑A4)))) :=
    r0.append (r1.append (r2.append (r3.append (r4))))
  exact produce_here w e0 e1 e2 e3 e4 f

end Hex.Honey.Forests.Court
