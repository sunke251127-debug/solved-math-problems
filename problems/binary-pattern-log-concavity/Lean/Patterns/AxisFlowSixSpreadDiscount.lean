import Patterns.AxisFlowSixWindowPair

/-!
# Paying the weight of the signed correction

Completing a square spends the extra 1/24. When the weight vanishes, the unweighted product bound suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem reserve (hl : 0 ≤ L) :
    6*(7/(L+30))^2+7/(L+30) ≤ 8/(L+8) := by
  field_simp
  linarith only [sq_nonneg (L-40)]

theorem credit_pay (hk : k ≤ s) (hl : 0 ≤ L) (h : 0 < credit k L) (Y : ℝ) :
    (Y-1)^2-(8/(L+8)-3/(2*((s:ℝ)+1))) ≤
      25/24*(Y-1)^2-credit k L*Y := by
  have he : credit k L=7/(L+30)-3/(2*((k:ℝ)+1)) := by
    rw [credit] at h ⊢
    exact max_eq_right (le_of_not_gt fun ht => h.ne' (max_eq_left ht.le))
  have hx : credit k L ≤ 7/(L+30) := by rw [he]; exact sub_le_self _ (by positivity)
  have hy : 3/(2*((s:ℝ)+1)) ≤ 3/(2*((k:ℝ)+1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith only [show (k:ℝ) ≤ s by exact_mod_cast hk])
  linarith only [reserve hl,he,hy,pow_le_pow_left₀ h.le hx 2,
    sq_nonneg (Y-1-12*credit k L)]

theorem discount (hk : k ≤ s) (hl : 0 ≤ L) (hy : 0 < Y)
    (hc : 25/24*(Y-1)^2 ≤ X*Y)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hw : 1 ≤ w) (hr' : r ≤ s+1) (hw' : w ≤ s+1)
    (ht : n=sliceStart 6 s r i a+t) (hv : n=sliceStart 6 s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L) :
    let S := raisedRaw 6 s n r i a
    let T := raisedRaw 6 s n w j a
    0 < S.mid*T.mid →
    S.lo*T.hi ≤ Y*(S.mid*T.mid) → S.hi*T.lo ≤ Y*(S.mid*T.mid) →
    S.excess T ≤ (X-credit k L)*(S.mid*T.mid) := by
  rcases (credit_nn k L).eq_or_lt with h|h
  · intro S T hmid h₁ h₂
    have hS := raised_sound (by decide : 1 ≤ 6) hs hr hr' n i a
    have hT := raised_sound (by decide : 1 ≤ 6) hs hw hw' n j a
    rw [← h,sub_zero]
    refine product_excess (D:=0) hy hmid h₁ h₂ ?_ ?_
    · rw [sub_zero,one_mul,sq]
      exact hS.product_bound hT
    linarith only [hc,sq_nonneg (Y-1)]
  refine SixWindow.pair_excess (by decide : 5 ≤ 6) hs hr hw hr' hw' ht hv hm hy ?_
  linarith only [hc,credit_pay hk hl h Y]

end SixSpread

end Patterns.Weighted.AxisFlow
