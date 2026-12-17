import Patterns.StripOne
import Patterns.StripTwo
import Patterns.StripThree
import Patterns.StripSmallBase
import Patterns.StripFive

/-! Complete the remaining strip by the shortest delay. Beyond
three, every case follows from inequalities uniform in the width and score. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

namespace Window
variable (w : Window)

theorem complete : w.target := by
  have := w.hs
  have := w.he
  have := w.hr
  have := w.low
  have := w.high
  have := w.hp
  by_cases h1 : w.j=1
  · by_cases hp : 20 ≤ w.p
    · exact w.one_large h1 hp
    apply Cert.block_correct
    rw [show w.e=1 by omega,h1,show w.s=2 by omega]
    exact Cert.first _ w.hp (by omega)
  by_cases h2 : w.j=2
  · by_cases hp : 6 ≤ w.p
    · exact w.two_large h2 hp
    apply Cert.block_correct
    rw [h2]
    exact Cert.second _ _ _ w.hp (by omega) w.he (by omega) (by omega)
  by_cases h3 : w.j=3
  · by_cases hp : 6 ≤ w.p
    · exact w.odd_large 1 (by omega) (by omega)
    apply Cert.block_correct
    rw [h3]
    exact Cert.third _ _ _ w.hp (by omega) w.he (by omega) (by omega)
  by_cases h5 : w.j=5 ∧ w.p=3
  · exact w.five h5.1 h5.2
  rcases (show w.j=2*(w.j/2) ∨ w.j=2*(w.j/2)+1 by omega) with h|h
  · exact w.even_large _ h (by omega)
  exact w.odd_large _ h (by omega)

end Window

end Patterns.Weighted.Strip
