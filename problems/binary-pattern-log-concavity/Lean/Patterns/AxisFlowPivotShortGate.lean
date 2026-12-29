import Patterns.AxisFlowPivotSlotPrice

/-!
# An exact lower bound for the rate near the first available length

Start at residual one and remove two gates for each full step of three.
The initial rate involves just two ordinary binomial coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem first_five_rate (s q : ℕ) :
    6*scoreRate 5 s (q+1) 1 = ((s:ℝ)+q+2)*(s+q+3) := by
  rw [scoreRate,← mul_div_assoc,div_eq_iff (boxes_pos (by decide : 1 ≤ 5) _ _ _).ne',
    boxes_near (by decide : 1+2 < 5),boxes_near (by decide : 1 < 5),
    Nat.choose_symm_add (a:=s+(q+1)),Nat.choose_symm_add (a:=s+1+(q+1+1)),
    show (1:ℕ)+2=3 by decide,hit_cubic,Nat.choose_one_right]
  push_cast
  ring

theorem short_five_rate (hs : 4 ≤ s) (hd : 1 ≤ d)
    (hq : q+2*d ≤ s+1) (hu : q+2*d ≤ u+1) (hv : v+2 ≤ 3*d) :
    ((s:ℝ)+q+2)*(s+q+3) ≤ (d:ℝ)^2*9*scoreRate 5 s u v := by
  have h := WindowSlope.factor (by decide : 5 ≤ 5) hs
    (by omega : q+1+2*(d-1) ≤ s) (by omega : q+1+2*(d-1) ≤ u)
    (by omega : v ≤ 1+(5-2)*(d-1))
  rw [moveFactor,Nat.cast_sub hd] at h
  norm_num at h
  have hp := score_rate_pos (by decide : 1 ≤ 5) s u v
  rw [← first_five_rate]
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp.le]

theorem short_five_step (hs : k ≤ s) (hl : 1 ≤ w) (hw : w ≤ k+1)
    (hj : 2*j ≤ w) (hn : n = sliceStart 5 s w j a+(v+2)) (hd : 1 ≤ d)
    (hq : q+2*d ≤ s+1) (hu : q+2*d ≤ w-2*j+1) (hv : v+2 ≤ 3*d)
    (hs' : 4 ≤ s) :
    ((k:ℝ)+1)*((((w-2*j:ℕ):ℝ)+1)*((s:ℝ)+q+2)*(s+q+3))*(rawSlice 5 s n w j a).hi ≤
      (d:ℝ)^2*(9*((s:ℝ)+1)*(s+2))*(rawSlice 5 s n w j a).mid := by
  have he : ((k:ℝ)+1)*(((w-j:ℕ):ℝ)+1) ≤ ((s:ℝ)+1)*(s+2) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast (show k+1 ≤ s+1 by omega)
    exact_mod_cast (show w-j+1 ≤ s+2 by omega)
  have hc := raw_hi_rate (by decide) hj hn
  have h := short_five_rate hs' hd hq hu hv
  have hT := raw_sound (by decide : 1 ≤ 5) (by omega : 1 ≤ s) (by omega : 1 ≤ w) n j a
  linarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ ((k:ℝ)+1)*(((w-2*j:ℕ):ℝ)+1)*(rawSlice 5 s n w j a).hi from
        mul_nonneg (by positivity) hT.upper),
    congrArg (fun x : ℝ => (k+1:ℝ)*(d:ℝ)^2*x) hc,
    mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg (d:ℝ)) hT.center)]

end Patterns.Weighted.AxisFlow
