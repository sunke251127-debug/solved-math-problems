import Patterns.AxisFlowTransportEarlyLeft

/-!
# Growth of the upper score at an arbitrary residual length

One upper-score factor costs (s+1)(s+2) in the prefix comparison.
This covers both the score normalization and the additional site
in the binomial multiplicity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem choose_ahead (hj : 2*j ≤ w) :
    (((w-2*j:ℕ):ℝ)+1)*((w-j+1).choose j:ℝ) =
      (((w-j:ℕ):ℝ)+1)*((w-j).choose j:ℝ) := by
  have he := Nat.choose_mul_succ_eq (w-j) j
  rw [show w-j+1-j = w-2*j+1 by omega,mul_comm,mul_comm _ (w-2*j+1)] at he
  exact_mod_cast he.symm

theorem score_upper_step (hp : 2 ≤ p) (hs : k ≤ s) (hw : w ≤ k+1)
    (hj : 2*j ≤ w) (hn : n = sliceStart p s w j a+2+t) :
    ((k:ℝ)+1)*(((w-2*j:ℕ):ℝ)+1)*(rawSlice p s n w j a).hi ≤
      ((t:ℝ)+1)*(t+2)*(rawSlice p s n w j a).mid := by
  rw [raw_hi_at hp (by omega : 2*j ≤ w+1) hn,
    raw_mid_at hp hj (by omega : n = sliceStart p s w j a+(t+2)),
    show w+1-2*j=w-2*j+1 by omega]
  have he : ((k:ℝ)+1)*(((w-j:ℕ):ℝ)+1) ≤ ((s:ℝ)+1)*(s+2) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast (show k+1 ≤ s+1 by omega)
    exact_mod_cast (show w-j+1 ≤ s+2 by omega)
  have hr := (right_component p s (w-2*j) t).1
  have hh := mul_le_mul_of_nonneg_right he (boxes_nn p (s+1) (w-2*j+1) t)
  have hy := mul_le_mul_of_nonneg_left (hh.trans hr) (Nat.cast_nonneg (α:=ℝ) ((w-j).choose j))
  have hl := congrArg (fun x : ℝ => ((k:ℝ)+1)*x*boxes p (s+1) (w-2*j+1) t)
    (choose_ahead hj)
  linarith only [hl,hy]

end Patterns.Weighted.AxisFlow
