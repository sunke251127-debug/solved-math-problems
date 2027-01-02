import Patterns.AxisFlowStairPin

/-!
# A quadratic lower bound on the anchored minor

The first difference bound changes direction once.
Subtract the quadratic with that first difference.
Its error has its minimum at the anchor and is zero there.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

def pinCurve (p : ℕ) (x : ℝ) := x*(4*p-1+x)

def pinError (p : ℕ) (f : ℕ → ℝ) (b a : ℕ) :=
  4*(p:ℝ)*pin f b a - pinCurve p ((b:ℝ)+1-a)*pin f b b

theorem pin_step (p b a : ℕ) (f : ℕ → ℝ) :
    pinError p f b a - pinError p f b (a+1) =
      4*(p:ℝ)*(pin f b a-pin f b (a+1)) - 2*(2*p+(b:ℝ)-a)*pin f b b := by
  unfold pinError pinCurve
  push_cast
  ring

theorem pin_minimum (p b : ℕ) (f : ℕ → ℝ) :
    pinError p f b (b+1) = 0 := by
  rw [pinError,pin_at]
  unfold pinCurve
  push_cast
  ring

theorem Fast.pin_bound (hf : Fast p f) (h : a ≤ b+1+p) :
    pinCurve p ((b:ℝ)+1-a)*pin f b b ≤ 4*(p:ℝ)*pin f b a := by
  apply sub_nonneg.mp
  change 0 ≤ pinError p f b a
  rcases le_total a (b+1) with ha|ha
  · have he (q : ℕ) (hq : a ≤ q) (hu : q ≤ b+1) :
        pinError p f b q ≤ pinError p f b a := by
      induction q,hq using Nat.le_induction with
      | base => exact le_rfl
      | succ q _ ih =>
        refine le_trans ?_ (ih (by omega))
        apply sub_nonneg.mp
        rw [pin_step]
        linarith only [hf.pin_before (by omega : q ≤ b)]
    rw [← pin_minimum p b f]
    exact he (b+1) ha le_rfl
  induction a,ha using Nat.le_induction with
  | base => exact (pin_minimum p b f).ge
  | succ a ha ih =>
    apply (ih (by omega)).trans
    have hh := pin_step p b a f
    linarith only [hh,hf.pin_after (by omega : b ≤ a) (by omega)]

end Patterns.Weighted.AxisFlow
