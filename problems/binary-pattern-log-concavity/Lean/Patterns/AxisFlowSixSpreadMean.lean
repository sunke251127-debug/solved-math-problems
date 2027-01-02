import Patterns.AxisFlowSixSpreadEqual

/-!
# A shared mean position

The mean depends only on the total number of hits. Each boundary cut changes the position by at most one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

def position (c : Center) (h : ℕ) :=
  2*(c.n+1)-(2*(offset c+orderAt c+slotsAt c)+4*h)

def mean (c : Center) (h : ℕ) := (position c h:ℝ)/2

theorem mean_bound (he : e ≤ 1) (hh : h ≤ 1)
    (ht : c.n=sliceStart 6 (orderAt c) (slotsAt c-e) i (offset c)+t)
    (hv : c.n=sliceStart 6 (orderAt c) (slotsAt c-h) j (offset c)+v) :
    (t:ℝ)+v ≤ 2*mean c (i+j) := by
  rw [mean,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact_mod_cast (show t+v ≤ position c (i+j) by
    unfold position
    unfold sliceStart at ht hv
    omega)

theorem mean_range (he : e ≤ 1) (hi : j ≤ i)
    (ht : c.n=sliceStart 6 (orderAt c) (slotsAt c-e) i (offset c)+t) :
    2*(t:ℝ)+4*(i-j:ℕ) ≤ 2*mean c (i+j) ∧
      2*mean c (i+j) ≤ 2*(t:ℝ)+4*(i-j:ℕ)+2 := by
  rw [mean,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hx : 2*t+4*(i-j) ≤ position c (i+j) ∧
      position c (i+j) ≤ 2*t+4*(i-j)+2 := by
    unfold position
    unfold sliceStart at ht
    omega
  exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩

end SixSpread

end Patterns.Weighted.AxisFlow
