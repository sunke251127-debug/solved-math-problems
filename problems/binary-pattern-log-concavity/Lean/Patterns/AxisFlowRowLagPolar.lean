import Patterns.AxisFlowRowSingle
import Patterns.AxisFlowLagPairs
import Patterns.DimerConeOrder

/-!
# From the integer table to real adjacent inequalities

The extra prefix at the last length equals the old
prefix plus the middle entry. Only one prefix is
therefore needed on each side of the mixed term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def adjacentMix (s t : ℕ) (F G : Coeffs) :=
  let f := F t
  let g := F (t+1)
  let j := F (t+2)
  let b := (unitPart ⊛ F) (t+1)
  let x := G t
  let y := G (t+1)
  let w := G (t+2)
  let c := (unitPart ⊛ G) (t+1)
  2*(s:ℝ)*(2*(g*y)+(g-j)*c+(y-w)*b)-w*(f+g)-j*(x+y)

theorem adjacent_from_mix (h : ∀ t, 1 ≤ t → 0 ≤ adjacentMix s t F F) : Adjacent s F := by
  intro i hi
  cases i with
  | zero => omega
  | succ t =>
    have ht := h t (by omega)
    unfold adjacentMix at ht
    rw [Nat.add_sub_cancel,unit_step _ (t+1),show t+1+1=t+2 by omega]
    linarith only [ht]

theorem adjacent_cone {us : List Grid.Corner} (hh : 1 ≤ h) (hp : 5 ≤ p)
    (ok : LagGrid.Valid h s us) (hf : Cone p h h us F) : Adjacent s F := by
  apply adjacent_from_mix
  intro t hl
  apply hf.polar hf (adjacentMix s t)
  · intros; unfold adjacentMix; ring
  · intros; simp only [adjacentMix,Length.add_right,Pi.add_apply]; ring
  · intros; simp only [adjacentMix,right_scale,Pi.smul_apply,smul_eq_mul]; ring
  intro u hu v hv
  have ht : (0:ℝ) ≤ (LagGrid.delta h s u v p t:ℝ) := by
    exact_mod_cast (ok u hu v hv _ _ hp hl).2
  simp only [adjacentMix,corner_extra,corner_eq _ _ _ hh,
    corner_eq _ _ _ (show 1 ≤ h+1 by omega)]
  push_cast [LagGrid.delta] at ht
  exact ht

end RowNewton

end Patterns.Weighted.AxisFlow
