import Patterns.AxisFlowUlcThree

/-!
# The three neighboring rows at a fixed boundary weight

Adjacent hit counts change the number of bounded factors by two
and translate the length by p−2. The same shift inequality works
with a common positive marker, including at the first length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def shiftCost (s : ℕ) : ℝ := if s = 3 then 2 else sharpCost s

theorem shift_nonneg (hs : 3 ≤ s) : 0 ≤ shiftCost s := by
  unfold shiftCost
  split
  · norm_num
  exact (sharp_cost_range (s:=s) (by omega)).1

theorem shift_upper (hs : 3 ≤ s) : shiftCost s ≤ 2 := by
  unfold shiftCost
  split
  · exact le_rfl
  exact (sharp_cost_range (s:=s) (by omega)).2

theorem box_shift_bound (hp : 2 ≤ p) (hs : 3 ≤ s) (q t : ℕ) (hq : q+3 ≤ s) :
    boxes p s (q+4) (p-2+(p-2+t)) * boxes p s q t ≤
      shiftCost s * boxes p s (q+2) (p-2+t)^2 := by
  by_cases h : s = 3
  · have hh : q=0 := by omega
    subst s q
    exact three_boxes hp t
  have he := (power_base (p:=p) (by omega) q).sharp_shift (by omega : 4 ≤ s) (p-2) t
  rw [power_pile] at he
  simp only [hitSquare,Nat.sub_add_cancel hp,Length.assoc] at he
  rw [shiftCost,if_neg h]
  exact he

theorem blend_shift_bound (hp : 2 ≤ p) (hs : 4 ≤ s) (hx : 0 < x) (hu : x ≤ 1)
    (q t : ℕ) :
    hitBlend p s (q+4) x (p-2+(p-2+t)) * hitBlend p s q x t ≤
      shiftCost s * hitBlend p s (q+2) x (p-2+t)^2 := by
  have he := ((lead_base p hx hu).product (power_base (p:=p) (by omega) q)).sharp_shift hs (p-2) t
  simp only [blend_pile,hitSquare,Nat.sub_add_cancel hp,Length.assoc (gate p) (gate p),blend_gate] at he
  rw [shiftCost,if_neg (by omega : s ≠ 3)]
  exact he

end Patterns.Weighted.AxisFlow
