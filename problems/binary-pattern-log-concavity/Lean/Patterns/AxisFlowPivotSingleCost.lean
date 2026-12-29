import Patterns.AxisFlowPivotSingleShift

/-!
# The off-diagonal allowance at width five

Reserve the finite slot correction in the price of the smaller hit
index. The reverse comparison then needs only a lower bound of twenty
on the previous-hit ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def slotSlope (k j : ℕ) : ℝ := ((k:ℝ)+2)/(3*((k:ℝ)+2-j))

theorem slot_slope_lower (hj : j ≤ k+1) : 1/3 ≤ slotSlope k j := by
  have ht : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  unfold slotSlope
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith only [Nat.cast_nonneg (α:=ℝ) j]

theorem five_slots_poly (hx : 0 ≤ X) (hy : 0 ≤ Y) (hl : 0 ≤ L) :
    12*(X+2)*(X+2*(1+Y)+3+L) ≤ 20*(X+(1+Y)+1+L)*(X+1+2*(1+Y)) := by
  have he : 0 ≤ 40*Y^2+40*Y*L+36*Y*X+92*Y+8*L*X+36*L+8*X^2+16*X :=
    by positivity
  linarith only [he]

theorem five_slots (hd : 1 ≤ d) (hm : m=q+d+j) (hk : k ≤ q+2*(d+j)+1) :
    12*((q:ℝ)+2)*((k:ℝ)+2-j) ≤ 20*((m:ℝ)+1)*(q+1+2*d) := by
  have he : (k:ℝ) ≤ q+2*((d:ℝ)+j)+1 := by exact_mod_cast hk
  have ht : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [hm,Nat.cast_add,Nat.cast_add]
  linarith only [five_slots_poly (Nat.cast_nonneg (α:=ℝ) q) (sub_nonneg.mpr ht)
    (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_left he (show 0 ≤ (q:ℝ)+2 by positivity)]

end Patterns.Weighted.AxisFlow
