import Patterns.AxisFlowTileOrder
import Patterns.AxisCenter
import Patterns.DimerBridge

/-!
# The length minor for literal counts at every weight

Keep both actual run lengths and the orientation fixed.
Neither the length nor the score has a cutoff. The unmarked
base path and the first-slot correction enter with their
original coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z z : ℝ} {n u : ℕ}

theorem word_minor (w : Family Z) (hp : w.a+w.b=2 ∨ w.a+w.b=3) (k : ℕ)
    (hn : 1 ≤ n) (hnu : n ≤ u) :
    w.words u k * w.words n (k+1) ≤ w.words n k * w.words u (k+1) := by
  rw [Dimer.words w u k (hn.trans hnu),Dimer.words w n _ hn,
    Dimer.words w n _ hn,Dimer.words w u _ (hn.trans hnu),
    show k+1+w.model.rowShift=k+w.model.rowShift+1 by omega]
  exact adjacent_order hp w.model (legs w) (k+w.model.rowShift)
    (n-w.offset+1) (u-w.offset+1) (by omega)

theorem length_minor (c : Axis.Center) (hp : c.p=2 ∨ c.p=3) (hz : 0 ≤ z)
    (k : ℕ) (hn : 1 ≤ n) (hnu : n ≤ u) :
    count c.base c.start (c.a+1) (c.b+1) z u k *
      count c.base c.start (c.a+1) (c.b+1) z n (k+1) ≤
    count c.base c.start (c.a+1) (c.b+1) z n k *
      count c.base c.start (c.a+1) (c.b+1) z u (k+1) :=
  word_minor (c.atWeight z hz) hp k hn hnu

end Patterns.Weighted.AxisFlow
