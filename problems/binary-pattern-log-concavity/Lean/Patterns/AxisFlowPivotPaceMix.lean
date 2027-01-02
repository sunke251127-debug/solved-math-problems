import Patterns.AxisFlowPivotPaceThree

/-!
# Mixed products in the same hit index

Only neighboring slot counts are paired. The placement ratio of
either mixed product is at most one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveMix (t v : ℕ) := (v:ℝ)*(v-1)/(((t:ℝ)+1)*(t+2))

theorem five_mix_nn (t v : ℕ) : 0 ≤ fiveMix t v := by
  cases v with
  | zero => simp [fiveMix]
  | succ v =>
    rw [fiveMix,Nat.cast_succ,add_sub_cancel_right]
    positivity

theorem five_mix_rate (hs : 1 ≤ s) (hu : q ≤ u+1) (hr : q ≤ s+1)
    (hv : v ≤ t) (ht : t ≤ v+3) :
    scoreLift s*scoreRate 5 (s-1) (q-1) t ≤
      fivePace s^3*fiveMix t (v+2)*scoreRate 5 s u v := by
  have hp : 1 ≤ 5 := by decide
  apply (score_lift_rate hp hs (by omega : q-1 ≤ s) t).trans
  have h := five_pace_three s (by omega : q-1 ≤ u) hv ht
  rw [fiveMix,Nat.cast_add]
  push_cast
  field_simp
  linarith only [h]

theorem five_mix_slots (hr : 2*i+1 ≤ r) (hw : r ≤ w+1) :
    ((r-2*i:ℕ):ℝ)*(((w-i:ℕ):ℝ)+1) ≤
      ((r-i:ℕ):ℝ)*(((w-2*i:ℕ):ℝ)+1) := by
  have hh : ((r-2*i:ℕ):ℝ) ≤ ((w-2*i:ℕ):ℝ)+1 := by
    exact_mod_cast (show r-2*i ≤ w-2*i+1 by omega)
  rw [show ((r-i:ℕ):ℝ) = ((r-2*i:ℕ):ℝ)+i by exact_mod_cast (show r-i=r-2*i+i by omega),
    show ((w-i:ℕ):ℝ) = ((w-2*i:ℕ):ℝ)+i by exact_mod_cast (show w-i=w-2*i+i by omega)]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) i)]

end Patterns.Weighted.AxisFlow
