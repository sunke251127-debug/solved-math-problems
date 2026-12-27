import Patterns.AxisFlowWavePoly
import Patterns.AxisFlowArcBoundary

/-!
# Separating the common rate and the centered mark

The marking of a dimer is twice the common rate.
The boundary consumes one slot without receiving
that mark. The identity is polynomial in both tile
weights and holds also for a double root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem wave_row (p s r a : ℕ) (z w : ℝ) (X : ℂ) :
    arcRow p s r a z w X = arcFree s a X*waveValue (arcStep p X) (z*X^p) w r := by
  cases r with
  | zero => simp [arcRow,arcBase,wave_tile,waveValue,waveF]
  | succ j =>
    simp only [arcRow,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,arcBase,wave_tile,waveValue]
    ring

theorem wave_row_mark (p s r a : ℕ) (z w t : ℝ) (X : ℂ) (hm : 2*M = 1+(t:ℂ)*p)
    (hj : J = (t:ℂ)*arcCost p X-M*arcStep p X) :
    arcRowMark p s r a z w t z X =
      arcFree s a X*(((t:ℂ)*freeRate s a X+r*M)*waveValue (arcStep p X) (z*X^p) w r -
        (w:ℂ)*M*waveF (arcStep p X) (z*X^p) r + J*waveMark (arcStep p X) (z*X^p) w r) := by
  cases r with
  | zero =>
    simp [arcRowMark,arcBaseMark,arcTile,arcMark,waveValue,waveMark,waveU,waveF]
  | succ j =>
    have hv (i : ℕ) := wave_mark p z t X i hm hj
    simp only [arcRowMark,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,
      arcBaseMark,wave_tile,hv,waveValue,waveMark]
    push_cast
    ring

end Patterns.Weighted.AxisFlow
