import Patterns.AxisFlowFibreOrder

/-!
# Two consecutive comparisons at fixed degree

Only the unmarked tracks need to be kernels. The last row
in a comparison may have one more slot than there are free
positions, since the proof uses the preceding kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

variable (m p s)

theorem track_top (i : ℕ) :
    track m p (i+2) s=capped p ⊛ track m p (i+1) s + m.z • delay (track m p i s) p := by
  rw [← tiled_track,polynomial,Length.add_left,scale_product,Length.assoc,Length.assoc,
    tiled_track,tiled_track,point_shift _ (by rfl)]

theorem track_first :
    track m p 1 s=capped p ⊛ track m p 0 s + m.boundary • track m p 0 s := by
  rw [← tiled_track,polynomial,Length.add_left,scale_product,← tiled_track _ _ _ 0,
    polynomial,Length.comm (parts unitPart 0),identity_right]

variable {m p s}

theorem bare_pair (h : RegularPairs p m.z) (hi : i ≤ s+1) :
    Strip.Bracket p (track (Weighted.bare m) p i s) (track (Weighted.bare m) p (i+1) s) := by
  induction i with
  | zero =>
    rw [track_first]
    exact Strip.begin_order (bare_kernel h hi) (Weighted.bare m).hb
  | succ i ih =>
    rw [track_top]
    exact (ih (by omega)).next (bare_kernel h hi) (Weighted.bare m).hz

theorem bare_skip (h : RegularPairs p m.z) (hi : i ≤ s) :
    Precedes (track (Weighted.bare m) p i s) (track (Weighted.bare m) p (i+2) s) := by
  rw [track_top]
  have hf := bare_kernel h (by omega : i ≤ s+1)
  have hg := bare_kernel h (by omega : i+1 ≤ s+1)
  exact mix_right (ordered_cap (bare_pair h (by omega : i ≤ s+1)).1 hf hg p)
    (hf.to_delay _) (Weighted.bare m).hz

end Fibre

end Patterns.Weighted.AxisFlow
