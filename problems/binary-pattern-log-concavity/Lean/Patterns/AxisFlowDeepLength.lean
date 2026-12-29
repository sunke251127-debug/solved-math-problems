import Patterns.AxisFlowCapacity

/-!
# A width-independent reserve for long rows

At widths one, two and three replace the width
by four only for the length test. The argument of
the loss and the word count retain the true width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ} {x y z u v : ℝ}

theorem deep_reserve (hl : (3*i+4)*max p 4 ≤ n) :
    DeepRoom p (i+1) n (i+2) 0 := by
  have ht := Nat.mul_le_mul_left (i+2) (le_max_left p 4)
  rw [show (3*i+4)*max p 4=(i+2)*max p 4+2*(i+1)*max p 4 by ring] at hl
  unfold DeepRoom
  omega

theorem deep_half (hl : (3*i+4)*max p 4 ≤ n) (hs : s ≤ i+1) :
    Half p n i 0 s := by
  have ht := half_long (le_max_right p 4) hl hs
  have hu := Nat.mul_le_mul_left i (le_max_left p 4)
  unfold Half at *
  omega

theorem deep_no_boundary (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j+1 ≤ R) (ha : DeepRoom p R n (2*j+3) a) (hs : s ≤ R)
    (hm : m.boundary = 0) :
    0 ≤ deltaRow m p n (2*j+1) a s := by
  apply le_trans _ (deep_cassini_even m hp hr hi ha hs)
  rw [hm,zero_mul,sub_zero,← sq]
  exact mul_nonneg (pow_nonneg m.hz _) (sq_nonneg _)

end Patterns.Weighted.AxisFlow
