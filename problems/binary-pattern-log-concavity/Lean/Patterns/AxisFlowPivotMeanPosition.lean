import Patterns.AxisFlowPivotForwardTest

/-!
# One residual bound for each hit total

At a fixed total of hits the sum of residual lengths can only vary
by the number of boundary slots removed. Keeping both slots available
as a length allowance works for all four pairs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fivePosition (c : Center) (h : ℕ) :=
  2*(c.n+1)-(2*(offset c+orderAt c+slotsAt c)+3*h)

def fiveMean (c : Center) (h : ℕ) := (fivePosition c h:ℝ)/2

theorem five_mean_bound (he : e ≤ 1) (hh : h ≤ 1)
    (ht : c.n=sliceStart 5 (orderAt c) (slotsAt c-e) i (offset c)+t)
    (hv : c.n=sliceStart 5 (orderAt c) (slotsAt c-h) j (offset c)+v) :
    (t:ℝ)+v ≤ 2*fiveMean c (i+j) := by
  rw [fiveMean,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact_mod_cast (show t+v ≤ fivePosition c (i+j) by
    unfold fivePosition
    unfold sliceStart at ht hv
    omega)

theorem five_mean_range (he : e ≤ 1) (hi : j ≤ i)
    (ht : c.n=sliceStart 5 (orderAt c) (slotsAt c-e) i (offset c)+t) :
    2*(t:ℝ)+3*(i-j:ℕ) ≤ 2*fiveMean c (i+j) ∧
      2*fiveMean c (i+j) ≤ 2*(t:ℝ)+3*(i-j:ℕ)+2 := by
  rw [fiveMean,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hx : 2*t+3*(i-j) ≤ fivePosition c (i+j) ∧
      fivePosition c (i+j) ≤ 2*t+3*(i-j)+2 := by
    unfold fivePosition
    unfold sliceStart at ht
    omega
  exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩

end Patterns.Weighted.AxisFlow
