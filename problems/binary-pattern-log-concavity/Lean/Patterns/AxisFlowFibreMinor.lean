import Patterns.AxisFlowFibreBracket

/-!
# Restoring the first edge in the fixed-degree order

Both crossed terms of the mixture are ordered. This gives
a comparison for arbitrary lengths, plus one for consecutive
binomial degrees by adjoining a free position.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem track_order (h : RegularPairs p m.z) (hi : i ≤ s+1) :
    Precedes (track m p i s) (track m p (i+1) s) := by
  cases i with
  | zero =>
    rw [track_first]
    have hh : track m p 0 s = track (Weighted.bare m) p 0 s := by
      rw [← tiled_track,← tiled_track,polynomial,polynomial]
    rw [hh]
    exact (Strip.begin_order (bare_kernel h hi) m.hb).1
  | succ i =>
    rw [split_track m p i,split_track m p (i+1)]
    apply mix_left _ _ m.hb
    · exact mix_right (bare_pair h hi).1 (fun _ _ _ => le_of_eq (mul_comm _ _)) m.hb
    exact mix_right (bare_skip h (by omega)) (bare_pair h (by omega : i ≤ s+1)).1 m.hb

theorem raise (m : Model Z) (p s i : ℕ) :
    unitPart ⊛ track m p i s = track m p i (s+1) := by
  rw [← tiled_track,← tiled_track,Length.swap]
  rfl

theorem forward (h : RegularPairs p m.z) (hi : i ≤ s+1) (n : ℕ) :
    row m p s n i 0 * row m p (s+1) n (i+1) 0 ≤
      row m p s n (i+1) 0 * row m p (s+1) n i 0 := by
  change track m p i s (n+1)*track m p (i+1) (s+1) (n+1) ≤
    track m p (i+1) s (n+1)*track m p i (s+1) (n+1)
  rw [← raise,← raise,mul_comm (track m p (i+1) s (n+1))]
  exact peak (track_order h hi) unit_kernel.nn (n+1)

theorem minor (h : RegularPairs p m.z) (hi : i ≤ s+1) (hab : a ≤ b) :
    row m p s n i a*row m p s n (i+1) b ≤
      row m p s n i b*row m p s n (i+1) a := by
  simp only [← track_at]
  exact track_order h hi _ _ (by omega)

end Fibre

end Patterns.Weighted.AxisFlow
