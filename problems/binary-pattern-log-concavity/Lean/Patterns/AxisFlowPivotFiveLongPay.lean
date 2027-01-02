import Patterns.AxisFlowPivotFiveLong

/-!
# Discharging the long part of the forward test

The function Y plus its reciprocal increases from one onwards.
Compare its value on the two ratios, using the allowance already
proved for reverse products.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem ratio_transfer (hx : 1 ≤ X) (hy : X ≤ Y) (hf : 0 ≤ A)
    (hb : A*(Y-1)^2 ≤ B*Y) : A*(X-1)^2 ≤ B*X := by
  have hp : 0 < Y := zero_lt_one.trans_le (hx.trans hy)
  have hh : 1 ≤ X*Y := by
    simpa only [one_mul] using mul_le_mul hx (hx.trans hy) zero_le_one (zero_le_one.trans hx)
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right hb (zero_le_one.trans hx),
    mul_nonneg hf (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hh))]

theorem long_test (hk : 4 ≤ k) (hs : k ≤ s) (hu : s ≤ k+1) (hq : 1 ≤ q)
    (hr : k ≤ q+2*i+1) (hr' : q+2*i ≤ k+1) (hj : j < i)
    (hl : 0 ≤ L) (ht : 5*q ≤ 2*t+1) (hy : 1 ≤ fiveAhead s q t (i-j)) :
    (1+fiveFee L)*(fiveAhead s q t (i-j)-1)^2 ≤
      fiveLimit k s q (q+i) t i j L*fiveAhead s q t (i-j) := by
  have F : PairFrame 5 k s (q+2*i) (q+2*i) i j :=
    ⟨by decide,hk,hs,hu,hr,hr',hr,hr',by omega,by omega,hj⟩
  have he := F.five_turn (by omega) hl t
  dsimp only at he
  rw [Nat.add_sub_cancel,show q+2*i-i=q+i by omega] at he
  exact ratio_transfer hy (long_ratio hq (by omega) (by omega) ht)
    (by unfold fiveFee; positivity) he

end FiveMoment

end Patterns.Weighted.AxisFlow
