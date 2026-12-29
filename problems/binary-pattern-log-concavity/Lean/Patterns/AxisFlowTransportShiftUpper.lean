import Patterns.AxisFlowTransportProduct

/-!
# The upper entry against the opposite lower entry

Keep the exact binomial coefficients until the bounded parts
have been paired. This costs a rate increase with denominator
four times the score plus four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem shift_upper_cross (hx : 0 < X) (hd : 0 ≤ D) (hb : 0 ≤ B) (hy : 0 ≤ Y)
    (hc : C*U ≤ D*Y) (hh : B ≤ (1+(Y-X)/L)^2*A) :
    C*(U*B) ≤ upperFactor X Y L*(X*A*D) := by
  have he := mul_le_mul hc hh hb (mul_nonneg hd hy)
  unfold upperFactor
  rw [show Y/X*(1+(Y-X)/L)^2*(X*A*D)=D*Y*((1+(Y-X)/L)^2*A) by field_simp <;> ring]
  linarith only [he]

theorem PairFrame.shift_upper (F : PairFrame p k s r w i j) (hp : 5 ≤ p) (hr : 2*i ≤ r)
    (ht : n=sliceStart p s r i a+(t+2)) (hv : n=sliceStart p s w j a+v) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    S.hi*T.lo ≤ upperFactor (((r-2*i:ℕ):ℝ)+1) (shiftTop (r-2*i) (w-2*j):ℝ)
      (4*((k:ℝ)+1))*(S.mid*T.mid) := by
  have hp' : 1 ≤ p := by omega
  have hk := F.score
  have hs := F.free
  have hj := F.lt
  have hw := F.near
  have hw' := F.near'
  have hu : 2*j+1 ≤ w := by omega
  have hn : 0 < ((w-j:ℕ):ℝ) := by exact_mod_cast (show 0 < w-j by omega)
  have hx : 0 < ((r-2*i:ℕ):ℝ)+1 := by positivity
  obtain ⟨hS,hT⟩ := F.raw a n
  refine product_factor (mul_pos hx (score_rate_pos hp' s (r-2*i) t)) hn hS.center hT.center
    (raw_hi_rate (by omega) hr ht) (raw_lo_rate (by omega) (by omega) hu hv) ?_
  exact shift_upper_cross hx hn.le (score_rate_pos hp' _ _ _).le (by positivity)
    (F.shift_scale hr) (score_rate_quarter hp hk hs (F.reverse_slots ht hv) (by omega))

end Patterns.Weighted.AxisFlow
