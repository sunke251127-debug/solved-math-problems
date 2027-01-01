import BoughFieldsideRealize
import BoughMenu
import TwigFour
import TwigServeFive

/-! Realize every independent selection in the five bounded menu groups. -/
namespace Hex.Honey.Forests.Fieldside
open Radial Radial.RookFieldside Shores.Five
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4800000


theorem group0 : Serves [bay0,bay1] 3 :=
  serves3 (offers2 g0 1 0 0 (by decide)) (offers1 g1)

theorem group1 : Serves [bay2,bay3,bay4] 4 :=
  serves4 (offers3 g2 1 0 (by decide)) (offers1 g3) (offers1 g4)

theorem group2 : Serves [bay6,bay7,bay8,bay9] 5 :=
  serves5 (offers4 g6) (offers2 g7 1 0 0 (by decide)) (offers1 g8) (offers1 g9)

theorem group3 : Serves [bay5] 2 :=
  serves2 (offers1 g5)

theorem group4 : Serves [bay10,bay11,bay12] 4 :=
  serves4 (offers3 g10 1 0 (by decide)) (offers1 g11) (offers1 g12)

theorem supports {n x y z : ℕ} (h0 : x≤3) (h1 : y≤4) (h2 : (x+y)≤5) (h3 : z≤2) (h4 : (x+z)≤4)
    (f : n=total x y z) : Provides n x y z := by
  intro A0 p0 A1 p1 A2 p2 A3 p3 A4 p4
  obtain ⟨u0,u1,r0,e0⟩ := (group0 _ h0 _ p0).cut2
  obtain ⟨u2,u3,u4,r1,e1⟩ := (group1 _ h1 _ p1).cut3
  obtain ⟨u6,u7,u8,u9,r2,e2⟩ := (group2 _ h2 _ p2).cut4
  obtain ⟨u5,r3,e3⟩ := (group3 _ h3 _ p3).cut1
  obtain ⟨u10,u11,u12,r4,e4⟩ := (group4 _ h4 _ p4).cut3
  have w : Request lots [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12] ((↑A0 : Multiset ℕ)+((↑A1 : Multiset ℕ)+((↑A3 : Multiset ℕ)+((↑A2 : Multiset ℕ)+↑A4)))) :=
    r0.append (r1.append (r3.append (r2.append (r4))))
  have h : ((↑A0 : Multiset ℕ)+((↑A1 : Multiset ℕ)+((↑A3 : Multiset ℕ)+((↑A2 : Multiset ℕ)+↑A4))))=(↑A0 : Multiset ℕ)+(↑A1+(↑A2+(↑A3+↑A4))) := by
    ac_rfl
  rw [h] at w
  exact produce_here w e0 e1 e2 e3 e4 f

end Hex.Honey.Forests.Fieldside
