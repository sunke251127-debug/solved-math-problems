import PollenTarget

/-! Match the weight function to the certified classification row by row. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}

open Grow Grow.Saddle.Gauge

theorem assemble
    (h1 : CountsClasses (OfTree 1) 33531)
    (h2 : CountsClasses (OfTree 2) 22464)
    (h3 : CountsClasses (OfTree 3) 33872)
    (h4 : CountsClasses (OfTree 4) 35430)
    (h5 : CountsClasses (OfTree 5) 38943)
    (h6 : CountsClasses (OfTree 6) 13398)
    (h7 : CountsClasses (OfTree 7) 36187)
    (h8 : CountsClasses (OfTree 8) 37115)
    (h9 : CountsClasses (OfTree 9) 51199)
    (h10 : CountsClasses (OfTree 10) 43512)
    (h11 : CountsClasses (OfTree 11) 179939)
    (h12 : CountsClasses (OfTree 12) 141698)
    (h13 : CountsClasses (OfTree 13) 2038)
    (h14 : CountsClasses (OfTree 14) 58635)
    (h15 : CountsClasses (OfTree 15) 7562)
    (h16 : CountsClasses (OfTree 16) 74285)
    (h17 : CountsClasses (OfTree 17) 6802)
    (h18 : CountsClasses (OfTree 18) 124360)
    (h19 : CountsClasses (OfTree 19) 107298)
    (h20 : CountsClasses (OfTree 20) 42090)
    (h21 : CountsClasses (OfTree 21) 532)
    (h22 : CountsClasses (OfTree 22) 180716)
    (h23 : CountsClasses (OfTree 23) 17431)
    (h24 : CountsClasses (OfTree 24) 55493)
    (h25 : CountsClasses (OfTree 25) 240433)
    (h26 : CountsClasses (OfTree 26) 219936)
    (h27 : CountsClasses (OfTree 27) 75310)
    (h28 : CountsClasses (OfTree 28) 1950)
    (h29 : CountsClasses (OfTree 29) 25371)
    (h30 : CountsClasses (OfTree 30) 72437)
    (h31 : CountsClasses (OfTree 31) 218463)
    (h32 : CountsClasses (OfTree 32) 12370) : Tallies := by
  intro i g
  have v : i<32 := mem_range.mp g
  let j : Fin 32 := ⟨i,v⟩
  change CountsClasses (OfTree (j.val+1)) (shapes j.val)
  clear_value j
  fin_cases j
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32

end Books.Sections.Policy.Pollen
end Hex.Honey
