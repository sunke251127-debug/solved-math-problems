import Patterns.AxisFlowSixEdgeChecks

/-!
# Coverage of the reverse endpoint checks

The separation is positive. If the sum of separation and
the smaller index is greater than two, one of three lower
bounds on the indices applies.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem valid (hd : 1 ≤ d) (hi : 2 ≤ d+j) (hs : 4 ≤ s) (hh : 2*(d+j) ≤ s+2) :
    0 ≤ test (d:ℝ) j s := by
  have hx : 0 ≤ (s:ℝ)-4 := by exact sub_nonneg.mpr (by exact_mod_cast hs)
  have hy : 0 ≤ (s:ℝ)-(2*((d:ℝ)+j)-2) := by
    linarith only [show 2*((d:ℝ)+j) ≤ (s:ℝ)+2 by exact_mod_cast hh]
  by_cases he : d+j=2
  · rcases (show d=1 ∧ j=1 ∨ d=2 ∧ j=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [Nat.cast_one,show 4+((s:ℝ)-4)=s by ring] using first hx
    simpa only [Nat.cast_ofNat,Nat.cast_zero,show 4+((s:ℝ)-4)=s by ring] using second hx
  have hz : 2*((d:ℝ)+j)-2+((s:ℝ)-(2*((d:ℝ)+j)-2))=s := by ring
  by_cases ht : 3 ≤ d
  · simpa only [sub_add_cancel,hz] using
      large_sep (sub_nonneg.mpr (by exact_mod_cast ht : (3:ℝ) ≤ d)) (Nat.cast_nonneg j) hy
  by_cases hu : d=2
  · simpa only [sub_add_cancel,hz] using both
      (sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ d by omega) : (2:ℝ) ≤ d))
      (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ j by omega) : (1:ℝ) ≤ j)) hy
  simpa only [sub_add_cancel,hz] using large_slot
    (sub_nonneg.mpr (by exact_mod_cast hd : (1:ℝ) ≤ d))
    (sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ j by omega) : (2:ℝ) ≤ j)) hy

end SixEdge

end Patterns.Weighted.AxisFlow
