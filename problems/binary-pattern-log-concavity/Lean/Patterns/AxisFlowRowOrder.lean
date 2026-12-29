import Patterns.AxisFlowRowBatch
import Patterns.AxisFlowFibreMinor

/-!
# Changing the number of ordinary slots

For a single unmarked row use the factorial comparison
at fixed slot count. Likelihood-ratio order then moves
the upper row forward by up to two slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem bare_track (m : Model Z) (hi : i ≤ s) (hs : 1 ≤ s) :
    Condition s (track (Weighted.bare m) 3 i (s-1)) := by
  have ht := bare_tiles m (s-i) i
  rw [expansion,Nat.sub_add_cancel hi,show s=s-1+1 by omega,tiled_track] at ht
  rw [Nat.sub_add_cancel hs] at ht
  exact ht

theorem upper_order (m : Model Z) (hi : i ≤ s) (hij : i ≤ j) (hj : j ≤ i+2) :
    Precedes (track (Weighted.bare m) 3 i s) (track (Weighted.bare m) 3 j s) := by
  have hr : Fibre.SmoothPath 3 m.z := Fibre.short_path (Or.inr rfl) m.hz
  rcases (show j=i ∨ j=i+1 ∨ j=i+2 by omega) with rfl|rfl|rfl
  · exact fun _ _ _ => le_of_eq (mul_comm _ _)
  · exact (Fibre.bare_pair hr (by omega : i ≤ s+1)).1
  exact Fibre.bare_skip hr hi

theorem bridge (hf : Kernel F) (ht : Condition s F) (ho : Precedes (unitPart ⊛ F) G)
    (hu : 0 < (unitPart ⊛ F) n) (hg : 0 ≤ G n) :
    ((s:ℝ)+1)*F n*(unitPart ⊛ G) n ≤ (s:ℝ)*(unitPart ⊛ F) n*G n := by
  have ha := peak ho unit_kernel.nn n
  have he := factorial_bound hf ht n
  apply le_of_mul_le_mul_right _ hu
  linarith only [mul_le_mul_of_nonneg_right he hg,
    mul_le_mul_of_nonneg_left ha (mul_nonneg (by positivity : 0 ≤ (s:ℝ)+1) (hf.nn n))]

end RowNewton

end Patterns.Weighted.AxisFlow
