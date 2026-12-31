import PollenNumbers
import TrellisReport

/-! For every finite choice of congruence class representatives the certified bills count individual shapes exactly once. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}

open Grow Grow.Saddle.Gauge

theorem verified_shapes : Tallies :=
  assemble
    ShoreTree1.verified.number
    ShoreTree2.verified.number
    ShoreTree3.verified.number
    ShoreTree4.verified.number
    ShoreTree5.verified.number
    ShoreTree6.verified.number
    ShoreTree7.verified.number
    ShoreTree8.verified.number
    ShoreTree9.verified.number
    ShoreTree10.verified.number
    ShoreTree11.verified.number
    ShoreTree12.verified.number
    ShoreTree13.verified.number
    ShoreTree14.verified.number
    Completion.row_fifteen
    ShoreTree16.verified.number
    Completion.row_seventeen
    ShoreTree18.verified.number
    ShoreTree19.verified.number
    ShoreTree20.verified.number
    Completion.twenty_one
    ShoreTree22.verified.number
    Completion.row_twenty_three
    ShoreTree24.verified.number
    ShoreTree25.verified.number
    ShoreTree26.verified.number
    ShoreTree27.verified.number
    (SignedList.count.rewrite (fun _ => row28))
    ShoreTree29.verified.number
    ShoreTree30.verified.number
    ShoreTree31.verified.number
    ShoreTree32.verified.number

theorem exact_charge {p : Scale} {r : Fin n → Finset Pt} (w : p.weight=shapes)
    (z : Grow.Represents (fun A => Optimal A 10) r) (t : Plan) (L : List ℕ) :
    bill p L t=∑ l : Fin n, (t.run (readout L (r l))).2 :=
  weighted verified_shapes w z t L

end Books.Sections.Policy.Pollen
end Hex.Honey
