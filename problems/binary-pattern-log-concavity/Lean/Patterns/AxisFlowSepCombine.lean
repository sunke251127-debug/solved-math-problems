import Patterns.AxisFlowSepOrder

/-!
# Crossing after adding two free parts

The sum of an ordinary tile and the unweighted double tile is the
convolution of two free parts. Adding the same double-tile product on
both sides turns the crossing into one comparison at distance p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem step_double (p : ℕ) : Avoid.step p+domino p = unitPart ⊛ unitPart := by
  funext n
  rw [Pi.add_apply,free_pair,domino_at]
  cases n with
  | zero => simp [(step_kernel p).zero]
  | succ n =>
    rw [step_value]
    exact_mod_cast (show min n p+(n+1-p-1)=n+1-1 by omega)

theorem step_double_tiles (m : Model Z) (p c i n : ℕ) :
    (Avoid.step p ⊛ tiles m p c i) n+(domino p ⊛ tiles m p c i) n = tiles m p (c+2) i n := by
  change ((Avoid.step p ⊛ tiles m p c i)+(domino p ⊛ tiles m p c i)) n = _
  rw [← Length.add_left,step_double,Length.assoc,Dimer.extra,Dimer.extra]

theorem ApartRows.cross (h : ApartRows m p) (hp : 2 ≤ p) (c i n : ℕ) :
    (Avoid.step p ⊛ tiles m p c i) n * (domino p ⊛ tiles m p c (i+1)) n ≤
      (Avoid.step p ⊛ tiles m p c (i+1)) n * (domino p ⊛ tiles m p c i) n := by
  have hf : tiles m p (c+2) i n * tiles m p (c+2) (i+1) (n-p) ≤
      tiles m p (c+2) i (n-p) * tiles m p (c+2) (i+1) n := by
    by_cases hl : p ≤ n
    · exact h (c+2) i (n-p) n (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ p),
      (tiles_free m p (c+2) i).zero (by omega),
      (tiles_free m p (c+2) (i+1)).zero (by omega),mul_zero,zero_mul]
  rw [← double_shift,← double_shift,← step_double_tiles m p c i n,
    ← step_double_tiles m p c (i+1) n] at hf
  linarith only [hf]

end Patterns.Weighted.AxisFlow
