import Patterns.AxisFlowStemAbsorb

/-!
# The endpoint comparison in the actual binomial row

The center and the first unused position give positive
factors on both sides of the adjacent-binomial identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}
variable {A B M L D : ℝ}

namespace Stem

theorem endpoint_gain (hn : n=i+1+s+t) (hz : 0 < z) (hb : 0 < B)
    (hL : 0 ≤ L) (hD : 0 < D)
    (hd : ((s:ℝ)+1)*((t:ℝ)+1)*A ≤ (s:ℝ)*t*M)
    (he : z^i*L*shifted n s (i+1) ≤ D*B)
    (hf : -z*(z^i)^2*(shifted n s i*shifted n s (i+1)) ≤ B^2-M)
    (hp : 0 ≤ test (k:ℝ) s t z 1 L D) :
    Third.target z < ((k:ℝ)+1)*(1-A/B^2) := by
  have hy : 0 < shifted n s (i+1) := by
    rw [shifted,if_pos (by omega)]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply reserve_gain hb (by positivity) (by positivity) (by positivity) hd
  exact absorb (by positivity) (by positivity) (by positivity) hz.le
    (pow_pos hz i) hy hL hD (Fibre.adjacent_choose hn).1 he hf hp

end Stem

end Patterns.Weighted.AxisFlow
