import Patterns.AxisFlowTransportMoveEdgeEight

/-!
# All early lengths at widths five through eight

The width determines the remaining displacement. At lengths
zero and one after the offset, the upper limits on individual
parts have no effect.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem move_edge_count (hd : 3 ≤ d) (hu : d ≤ 6)
    (hs : q+4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*(d:ℝ)^2*((s-2+t).choose t:ℝ) ≤
      ((q:ℝ)+2)*(4/5)*((s+d+t).choose (d-2+t):ℝ) := by
  rcases (show d=3 ∨ d=4 ∨ d=5 ∨ d=6 by omega) with h|h|h|h <;> subst d <;> push_cast
  · exact move_edge_five hs hq ht
  · exact move_edge_six hs hq ht
  · exact move_edge_seven hs hq ht
  exact move_edge_eight hs hq ht

theorem move_edge_boxes (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*((p-2:ℕ):ℝ)^2*boxes p (s-1) (q-1) t ≤
      ((q:ℝ)+2)*(4/5)*boxes p s (q+2) (p-2-2+t) := by
  have hh := move_edge_count (by omega : 3 ≤ p-2) (by omega : p-2 ≤ 6)
    (by omega : q+4 ≤ s+q) hq ht
  rw [boxes_near (by omega : t < p),boxes_near (by omega : p-2-2+t < p),
    Nat.choose_symm_add (a:=s-1+(q-1)),Nat.choose_symm_add (a:=s+(q+2)),
    show s-1+(q-1)=s+q-2 by omega,
    show s+(q+2)+(p-2-2+t)=s+q+(p-2)+t by omega]
  exact hh

end Patterns.Weighted.AxisFlow
