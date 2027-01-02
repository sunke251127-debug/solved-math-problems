import Patterns.AxisFlowSpareCap

/-!
# A stronger boundary estimate

The three ordinary steps pay for four additional copies of the boundary term. The inequality is preserved by any number of free slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Spare

theorem three (hp : 4 ≤ p) (c n : ℕ) :
    4*(unitPart ⊛ domino p ⊛ parts unitPart c) n ≤
      (step p ⊛ step p ⊛ step p ⊛ parts unitPart c) n := by
  have h : ∀ i, ((4:ℝ) • domino p) i ≤ (capped p ⊛ step p ⊛ step p) i := capped_four hp
  have hh := mono_first (mono_conv h (free_nn c)) unit_kernel.nn n
  rw [scale_product,right_scale,Pi.smul_apply,smul_eq_mul,Length.assoc,
    Length.assoc,Length.swap unitPart (capped p),← Length.assoc (capped p) unitPart] at hh
  exact hh

theorem full (hp : 4 ≤ p) (hb : m.boundary ≤ 1) (c n : ℕ) :
    14*m.boundary*(unitPart ⊛ domino p ⊛ parts unitPart c) n ≤
      (step p ⊛ step p ⊛ tiles m p c 1) n := by
  have h : ∀ i, ((10:ℝ) • domino p) i ≤ (step p ⊛ step p) i := replace_ten hp
  have hh := mono_first (mono_conv h (free_nn c)) unit_kernel.nn n
  rw [scale_product,right_scale,Pi.smul_apply,smul_eq_mul,Length.assoc,
    Length.swap unitPart (step p),Length.swap unitPart (step p)] at hh
  have hx : 0 ≤ (unitPart ⊛ domino p ⊛ parts unitPart c) n :=
    convolve_nn unit_kernel.nn (double_nn p c) n
  rw [tiles,Avoid.edge,Length.add_left,scale_product,Length.add_right,right_scale,
    Length.add_right,right_scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hh m.hb,three hp c n,
    mul_le_mul_of_nonneg_right hb hx]

theorem penalty_bound (hp : 4 ≤ p) (hb : m.boundary ≤ 1) (c n : ℕ) :
    14*penalty m p c n ≤ ordinary m p c 1 n^2 := by
  have ht := peak ((first_smooth m p c).extend (step_kernel p).nn) (step_kernel p).nn n
  rw [penalty,ordinary]
  linarith only [ht,mul_le_mul_of_nonneg_left (full hp hb c n) (tiles_nn m p c 1 n)]

end Spare

end Patterns.Weighted.AxisFlow
