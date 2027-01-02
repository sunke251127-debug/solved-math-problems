import Patterns.AxisFlowPivotFifthValue
import Patterns.AxisFlowPivotDelayBudget

/-!
# All reverse pairs from width six

The fifth-power inequality covers exhausted slots even at
width five. From width six the interior bound also holds.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.fifth_edge (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (hi : 2*i = r+1) :
    ScoreSlice.Pays k i j (1/3) 0 (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  obtain ⟨hs,ht⟩ := F.raw a n
  have hm : (rawSlice p s n r i a).mid=0 := by
    apply le_antisymm _ hs.center
    apply le_of_not_gt
    intro hx
    have := ((raw_mid F.ranges.1).mp hx).1
    omega
  have hu : (rawSlice p s n r i a).lo=0 := by
    obtain ⟨hp,hs0,hr,_,_⟩ := F.ranges
    apply le_antisymm _ hs.lower
    apply le_of_not_gt
    intro hx
    have := ((raw_lower hp hs0 hr).mp hx).1
    omega
  rw [ScoreSlice.Pays,ScoreSlice.excess,hm,hu]
  linarith only [mul_le_mul_of_nonneg_left (F.fifth_value hp hl hi)
    (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem PairFrame.six_reverse_all (F : PairFrame p k s r w i j)
    (hp : 6 ≤ p) (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a)) :
    ScoreSlice.Pays k i j (1/3) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  rcases le_or_gt (2*i) r with hr|hr
  · exact F.six_reverse hp hr hl
  have hs := F.ranges.2.1
  have hm := F.raised_boundary (n:=n) (a:=a) (.inr hr)
  have he := (F.raised_reverse_range hl).1
  exact ScoreSlice.raised_edge hs hm
    (F.fifth_edge (by omega) (ScoreSlice.raised_reverse_zero hs hm hl) (by omega))

end Patterns.Weighted.AxisFlow
