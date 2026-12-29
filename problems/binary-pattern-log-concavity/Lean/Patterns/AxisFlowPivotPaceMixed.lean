import Patterns.AxisFlowPivotPaceMix

/-!
# A uniform comparison for adjacent slot counts

When either neighboring coefficient is zero the estimate follows
from nonnegativity. Otherwise the two residual lengths differ by at
most one, so the normalized rate uses at most three steps.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_mix_active (hs : 1 ≤ s) (hr : 2*i+1 ≤ r) (hw : r ≤ w+1)
    (hw' : w ≤ r+1) (hb : r ≤ s+1) (he : w ≤ s+1) (hw₀ : 1 ≤ w)
    (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w i a+(v+2)) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w i a
    S.lo*T.hi ≤ fivePace s^3*fiveMix t (v+2)*(S.mid*T.mid) := by
  have hp : 1 ≤ 5 := by decide
  have hS := raised_sound hp hs (by omega : 1 ≤ r) hb n i a
  have hT := raised_sound hp hs hw₀ he n i a
  have hm : 0 < ((r-i:ℕ):ℝ) := by exact_mod_cast (show 0 < r-i by omega)
  have hx : 0 < ((w-2*i:ℕ):ℝ)+1 := by positivity
  refine product_factor hm (mul_pos hx (score_rate_pos hp s (w-2*i) v)) hS.center hT.center
    (raised_lo_rate (by decide) hs hr ht) (raw_hi_rate (by decide) (by omega) hv) ?_
  unfold sliceStart at ht hv
  have hy := five_mix_rate hs (by omega : r-2*i ≤ w-2*i+1) (by omega)
    (by omega : v ≤ t) (by omega)
  have hh := mul_le_mul (five_mix_slots hr hw) hy
    (mul_pos (score_lift_pos hs) (score_rate_pos hp _ _ _)).le (by positivity)
  linarith only [hh]

theorem five_mix_upper (hs : 1 ≤ s) (hr : 1 ≤ r) (hw₀ : 1 ≤ w)
    (hw : r ≤ w+1) (hw' : w ≤ r+1) (hb : r ≤ s+1) (he : w ≤ s+1)
    (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w i a+v) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w i a
    S.lo*T.hi ≤ fivePace s^3*fiveMix t v*(S.mid*T.mid) := by
  intro S T
  have hS := raised_sound (by decide : 1 ≤ 5) hs hr hb n i a
  have hT := raised_sound (by decide : 1 ≤ 5) hs hw₀ he n i a
  have hn : 0 ≤ fivePace s^3*fiveMix t v*(S.mid*T.mid) :=
    mul_nonneg (mul_nonneg (pow_nonneg (five_pace_pos _).le _) (five_mix_nn _ _))
      (mul_nonneg hS.center hT.center)
  rcases lt_or_ge 0 (S.lo*T.hi) with h|h
  · have h₁ := ((raised_lower (by decide : 2 ≤ 5) hs hr).mp
      (pos_of_mul_pos_left h hT.upper)).1
    have h₂ := ((raised_upper (by decide : 2 ≤ 5)).mp (pos_of_mul_pos_right h hS.lower)).2
    obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ v by omega)
    rw [show v=b+2 by omega]
    exact five_mix_active hs h₁ hw hw' hb he hw₀ ht (by omega)
  exact h.trans hn

end Patterns.Weighted.AxisFlow
