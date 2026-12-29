import Patterns.AxisFlowTransportShiftSlots

/-!
# The residual number of bounded parts

Only a quarter of the difference in the two denominators is needed
in the remaining rate comparison. The maximum covers the case of
equal denominators.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def shiftTop (q u : ℕ) : ℕ := max (q+2) u

theorem score_rate_quarter (hp : 5 ≤ p) (hk : 4 ≤ k) (hs : k ≤ s)
    (hv : (p-2)*d+1+t ≤ v) (hu : u ≤ q+1+2*d) :
    scoreRate p (s-1) (u-1) v ≤
      (1+(((shiftTop q u:ℕ):ℝ)-((q:ℝ)+1))/(4*((k:ℝ)+1)))^2*scoreRate p s q t := by
  let a := u-1-(q+2*((3*d+1)/4)+1)
  have ht : u-1 ≤ q+a+2*((3*d+1)/4)+1 := by unfold a; omega
  have hd : 4*a+(q+1) ≤ shiftTop q u := by unfold a shiftTop; omega
  have hh : 4*(a:ℝ)+((q:ℝ)+1) ≤ (shiftTop q u:ℝ) := by exact_mod_cast hd
  have hp' : 1 ≤ p := by omega
  apply (score_rate_trim hp (by omega : 3 ≤ s) hv ht).trans
  apply (score_rate_square hp' hs (le_refl t) (Nat.le_add_right q a)).trans
  apply mul_le_mul_of_nonneg_right _ (score_rate_pos hp' _ _ _).le
  rw [Nat.cast_add,add_sub_cancel_left]
  apply pow_le_pow_left₀ (by positivity)
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem PairFrame.shift_scale (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    (((r-i:ℕ):ℝ)+1)*((w-2*j:ℕ):ℝ) ≤
      ((w-j:ℕ):ℝ)*(shiftTop (r-2*i) (w-2*j):ℝ) := by
  have hj := F.lt
  have hw := F.near
  have hu : 2*j+1 ≤ w := by omega
  have hy : w-2*j ≤ shiftTop (r-2*i) (w-2*j) := le_max_right _ _
  exact_mod_cast (show (r-i+1)*(w-2*j) ≤ (w-j)*shiftTop (r-2*i) (w-2*j) by
    rcases le_or_gt (r-i+1) (w-j) with h|h
    · exact Nat.mul_le_mul h hy
    have hq : r-i+1 ≤ shiftTop (r-2*i) (w-2*j)+j := by unfold shiftTop; omega
    have hm := Nat.mul_le_mul_right (w-2*j) hq
    have he := Nat.mul_le_mul_left j hy
    apply hm.trans
    rw [show w-j=w-2*j+j by omega,Nat.add_mul,Nat.add_mul (w-2*j) j,
      Nat.mul_comm (shiftTop _ _) (w-2*j)]
    exact Nat.add_le_add le_rfl he)

end Patterns.Weighted.AxisFlow
