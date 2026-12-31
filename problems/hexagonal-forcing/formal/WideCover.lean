import WideArm
import WideTurns
import SmallResult
import MenuResult

/-! Complete coverage by the admissible center shapes. The local
table for the third shape has no eligible port. -/
namespace Hex.Honey.World
open Finset Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {Z : Stock} {A : Finset Pt}

theorem cover_wide
    (m0 : TwoSeats best3_0 Fixed3A.sites addW Z)
    (m1 : TwoSeats best3_1 Fixed3B.sites addW Z)
    (m2 : TwoSeats best3_2 Fixed3C.sites addW Z)
    (m3 : TwoSeats best3_3 Fixed3D.sites addW Z)
    (a : Optimal A 11) : Within Z A := by
  obtain ⟨M,t⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,t⟩
  obtain ⟨z,j,h⟩ := D.eleven_center a
  have y := z.six h.1
  have g := D.six_optimal (by decide) a y
  obtain ⟨L,w,c,F,e⟩ := coverage3 remaining3 g
  simp only [bests3,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl|rfl
  · exact D.wide_seats a z h e
      (D.read_displays Fixed3A.identified Menu3A.checked Fixed3A.placed (by decide) a
        (D.target_three y).ge e.symm) m0
  · exact D.wide_seats a z h e
      (D.read_displays Fixed3B.identified Menu3B.checked Fixed3B.placed (by decide) a
        (D.target_three y).ge e.symm) m1
  · exact D.wide_seats a z h e
      (D.read_displays Fixed3C.identified Menu3C.checked Fixed3C.placed (by decide) a
        (D.target_three y).ge e.symm) m2
  · exact D.wide_seats a z h e
      (D.read_displays Fixed3D.identified Menu3D.checked Fixed3D.placed (by decide) a
        (D.target_three y).ge e.symm) m3

end Hex.Honey.World
