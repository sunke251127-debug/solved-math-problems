import Patterns.AxisFlowUlcPower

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

def shiftCost (s : ℕ) : ℝ := 1+5/(3*((s:ℝ)-2))

theorem shift_nonneg (hs : 7 ≤ s) : 0 ≤ shiftCost s := by
  have he : (7:ℝ) ≤ s := by exact_mod_cast hs
  have hn : 0 < (s:ℝ)-2 := by linarith
  unfold shiftCost
  positivity

theorem box_shift_bound (hp : 2 ≤ p) (hs : 7 ≤ s) (q t : ℕ) :
    boxes p s (q+4) (p-2+(p-2+t)) * boxes p s q t ≤
      shiftCost s * boxes p s (q+2) (p-2+t)^2 := by
  have he := (power_base (p:=p) (by omega) q).shift_bound hp hs t
  rw [power_pile] at he
  simp only [Length.assoc] at he
  exact he

theorem blend_shift_bound (hp : 2 ≤ p) (hs : 7 ≤ s) (hx : 0 < x) (hu : x ≤ 1)
    (q t : ℕ) :
    hitBlend p s (q+4) x (p-2+(p-2+t)) * hitBlend p s q x t ≤
      shiftCost s * hitBlend p s (q+2) x (p-2+t)^2 := by
  have he := ((lead_base p hx hu).product (power_base (p:=p) (by omega) q)).shift_bound hp hs t
  simp only [blend_pile,Length.assoc (gate p) (gate p),blend_gate] at he
  exact he

end Patterns.Weighted.AxisFlow
