import Patterns.AxisFlowTransportOrder

/-!
# Adding free and bounded components to a literal length row

The input shift a includes the cost of the dimers. Adding one
free coordinate and d bounded coordinates starts the new row
exactly d+1 positions later.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def lengthRow (p s q a : ℕ) : Coeffs := hitLag (a+s+q) (boxes p s q)

def lengthAdd (p d : ℕ) : Coeffs := hitLag (d+1) (reservoir ⊛ hitPower p d)

theorem length_add_nn (hp : 1 ≤ p) (d i : ℕ) : 0 ≤ lengthAdd p d i :=
  lag_nn (convolve_nn reservoir_base.nn (power_base hp d).nn) _ _

theorem length_walk (p s q a n : ℕ) :
    Space.walk p s n q a = lengthRow p s q a n := by
  rw [lengthRow,hitLag]
  split
  next hh => exact walk_boxes p (by omega)
  next hh => exact Space.below (by omega) p

theorem length_row_add (p s q a d : ℕ) :
    lengthAdd p d ⊛ lengthRow p s q a = lengthRow p (s+1) (q+d) a := by
  unfold lengthAdd lengthRow
  rw [lag_right,lag_left,lag_twice,Length.assoc,power_boxes,← boxes_sum,
    show a+s+q+(d+1) = a+(s+1)+(q+d) by omega]

theorem length_row_before (hp : 1 ≤ p) (s q a d : ℕ) :
    Precedes (lengthRow p s q a) (lengthRow p (s+1) (q+d) a) := by
  rw [← length_row_add,lengthRow,lag_right]
  exact lag_precedes ((boxes_base hp s q).before (length_add_nn hp d)) _

theorem walk_cross (hp : 1 ≤ p) (hq : q ≤ w) (s a n : ℕ) :
    Space.walk p s n q a * Space.walk p (s+2) n (w+1) a ≤
      Space.walk p (s+1) n (q+1) a * Space.walk p (s+1) n w a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hq
  have he := peak (length_row_before hp s q a d) (length_add_nn hp 1) n
  simp only [length_row_add] at he
  simp only [length_walk]
  exact he

end Patterns.Weighted.AxisFlow
