import Patterns.AxisFlowUlcThreeFirst

/-!
# A factor of two with four free coordinates

All lengths and widths are covered by three cases. This is the only
case with s = 3 needed in the order-r proof, since r ≤ 4.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem three_shift (d t : ℕ) :
    (hitSquare d ⊛ hitSquare d ⊛ threePile) (d+(d+t)) * threePile t ≤
      2*(hitSquare d ⊛ threePile) (d+t)^2 := by
  match t with
  | 0 => exact three_early (three_zero d)
  | 1 => exact three_early (three_one d)
  | t+2 => exact three_long (by omega) d

theorem three_boxes (hp : 2 ≤ p) (t : ℕ) :
    boxes p 3 4 (p-2+(p-2+t)) * boxes p 3 0 t ≤ 2*boxes p 3 2 (p-2+t)^2 := by
  have he := three_shift (p-2) t
  unfold hitSquare at he
  rw [Nat.sub_add_cancel hp] at he
  simp only [Length.assoc] at he
  exact he

end Patterns.Weighted.AxisFlow
