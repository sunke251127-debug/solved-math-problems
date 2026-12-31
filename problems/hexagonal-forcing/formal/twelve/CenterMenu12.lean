import CentralCover
import FiveClasses

/-! Top-level coverage interface for the exceptional eight-port centre and its two articulated 35-cell arms. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

open Charge
variable {Z : Stock} {A : Finset Pt}

theorem cover_centre12
    (m0 : TwoSeats best4_0 Fixed4A.sites addW Z)
    (m1 : TwoSeats best4_1 Fixed4B.sites addW Z)
    (m2 : TwoSeats best4_2 Fixed4C.sites addW Z)
    (m3 : TwoSeats best4_3 Fixed4D.sites addW Z)
    (m4 : TwoSeats best4_4 Fixed4E.sites addW Z)
    (m5 : TwoSeats best4_5 Fixed4F.sites addW Z)
    (m6 : TwoSeats best4_6 Fixed4G.sites addW Z)
    (m7 : TwoSeats best4_7 Fixed4H.sites addW Z)
    (g : Class12 .middle8 A) : Within Z A := by
  obtain ⟨a,D,rfl,j,w⟩ := g
  obtain ⟨z,h,_⟩ := D.middle_size12 a w
  obtain ⟨L,t,c,F,e⟩ := coverage4 remaining4 h
  simp only [bests4,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact D.centre_seats12 a w.rooted.binary w e
      (D.read_displays Fixed4A.identified Menu4A.checked Fixed4A.placed (by decide) a
        z.ge e.symm) m0
  · exact D.centre_seats12 a w.rooted.binary w e
      (D.read_displays Fixed4B.identified Menu4B.checked Fixed4B.placed (by decide) a
        z.ge e.symm) m1
  · exact D.centre_seats12 a w.rooted.binary w e
      (D.read_displays Fixed4C.identified Menu4C.checked Fixed4C.placed (by decide) a
        z.ge e.symm) m2
  · exact D.centre_seats12 a w.rooted.binary w e
      (D.read_displays Fixed4D.identified Menu4D.checked Fixed4D.placed (by decide) a
        z.ge e.symm) m3
  · exact D.centre_seats12 a w.rooted.binary w e
      (D.read_displays Fixed4E.identified Menu4E.checked Fixed4E.placed (by decide) a
        z.ge e.symm) m4
  · exact D.centre_seats12 a w.rooted.binary w e
      (D.read_displays Fixed4F.identified Menu4F.checked Fixed4F.placed (by decide) a
        z.ge e.symm) m5
  · exact D.centre_seats12 a w.rooted.binary w e
      (D.read_displays Fixed4G.identified Menu4G.checked Fixed4G.placed (by decide) a
        z.ge e.symm) m6
  · exact D.centre_seats12 a w.rooted.binary w e
      (D.read_displays Fixed4H.identified Menu4H.checked Fixed4H.placed (by decide) a
        z.ge e.symm) m7

end Hex.Honey.World
