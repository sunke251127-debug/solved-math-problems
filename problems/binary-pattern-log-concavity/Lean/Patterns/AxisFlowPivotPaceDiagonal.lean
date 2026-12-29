import Patterns.AxisFlowPivotPacePair

/-!
# A length-dependent diagonal estimate

The placement factors do not cost anything on the diagonal. The
lower row loses two length units relative to the upper one, including
at the first positions where the upper coefficient is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_drop_cross (hx : 0 ≤ X) (hm : X ≤ Y) (ha : 0 ≤ A)
    (hb : B ≤ D*A) (hd : 0 ≤ D) :
    X*B*(Y+1) ≤ D*(Y*((X+1)*A)) := by
  have hy : 0 ≤ Y := hx.trans hm
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ X*(Y+1) by positivity),
    mul_le_mul_of_nonneg_right hm (mul_nonneg hd ha)]

theorem five_diagonal_active (hs : 1 ≤ s) (hr : 2*i+1 ≤ r) (hw : r ≤ s+1)
    (ht : n=sliceStart 5 s r i a+(t+2)) :
    let S := raisedRaw 5 s n r i a
    S.lo*S.hi ≤ fiveDrop s (t+2)*S.mid^2 := by
  have hp : 1 ≤ 5 := by decide
  have hS := raised_sound hp hs (by omega : 1 ≤ r) hw n i a
  have hm : 0 < ((r-i:ℕ):ℝ) := by exact_mod_cast (show 0 < r-i by omega)
  have hq := score_rate_pos hp s (r-2*i) t
  dsimp only
  rw [sq]
  refine product_factor hm (mul_pos (show 0 < ((r-2*i:ℕ):ℝ)+1 by positivity) hq) hS.center hS.center
    (raised_lo_rate (by decide) hs hr ht) (raw_hi_rate (by decide) (by omega) ht) ?_
  refine five_drop_cross (by positivity) ?_ hq.le ?_ (five_drop_nn s (t+2))
  · exact_mod_cast (show r-2*i ≤ r-i by omega)
  apply (score_lift_rate hp hs (by omega : r-2*i-1 ≤ s) (t+2)).trans
  have hg := score_rate_gates hp s (r-2*i-1) 1 (t+2)
  rw [Nat.sub_add_cancel (show 1 ≤ r-2*i by omega)] at hg
  exact hg.trans (five_rate_pair _ _ _)

theorem five_diagonal (hs : 1 ≤ s) (hr : 1 ≤ r) (hw : r ≤ s+1)
    (ht : n=sliceStart 5 s r i a+t) :
    let S := raisedRaw 5 s n r i a
    S.lo*S.hi ≤ fiveDrop s t*S.mid^2 := by
  have hS := raised_sound (by decide : 1 ≤ 5) hs hr hw n i a
  dsimp only
  by_cases hl : 0 < (raisedRaw 5 s n r i a).lo
  · by_cases hu : 0 < (raisedRaw 5 s n r i a).hi
    · have hi := ((raised_lower (by decide : 2 ≤ 5) hs hr).mp hl).1
      have hx := ((raised_upper (by decide : 2 ≤ 5)).mp hu).2
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [show t=b+2 by omega]
      exact five_diagonal_active hs hi hw (by omega)
    rw [le_antisymm (le_of_not_gt hu) hS.upper,mul_zero]
    exact mul_nonneg (five_drop_nn _ _) (sq_nonneg _)
  rw [le_antisymm (le_of_not_gt hl) hS.lower,zero_mul]
  exact mul_nonneg (five_drop_nn _ _) (sq_nonneg _)

end Patterns.Weighted.AxisFlow
