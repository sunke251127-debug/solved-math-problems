import Patterns.AxisFlowSixSpreadCross

/-!
# Product decay for a single hit count

For any width at least five, apply two common pace steps and the one-gate comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem rate_pair (h₀ : 5 ≤ p) (s q t : ℕ) :
    scoreRate p s q (t+2) ≤ fiveDrop s (t+2)*scoreRate p s q t := by
  have hh := rate_step h₀ s q (t+1)
  rw [Nat.cast_succ,show t+1+1=t+2 by omega] at hh
  have ht : ((t:ℝ)+3)*(t+4)*scoreRate p s q (t+2) ≤
      fivePace s^2*(((t:ℝ)+1)*(t+2)*scoreRate p s q t) := by
    linarith only [hh,mul_le_mul_of_nonneg_left (rate_step h₀ s q t) (five_pace_pos s).le]
  have hp := (score_rate_pos (by omega : 1 ≤ p) s q t).le
  rw [fiveDrop,Nat.cast_add]
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < ((t:ℝ)+3)*(t+4) by positivity)
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (t:ℝ)+2+4 by positivity),
    show 0 ≤ fivePace s^2*((t:ℝ)+2)*scoreRate p s q t by positivity]

theorem diagonal_active (h₀ : 5 ≤ p) (hs : 1 ≤ s) (hr : 2*i+1 ≤ r) (hw : r ≤ s+1)
    (ht : n=sliceStart p s r i a+(t+2)) :
    let S := raisedRaw p s n r i a
    S.lo*S.hi ≤ fiveDrop s (t+2)*S.mid^2 := by
  have hp : 1 ≤ p := by omega
  have hS := raised_sound hp hs (by omega : 1 ≤ r) hw n i a
  have hm : 0 < ((r-i:ℕ):ℝ) := by exact_mod_cast (show 0 < r-i by omega)
  have hq := score_rate_pos hp s (r-2*i) t
  dsimp only
  rw [sq]
  refine product_factor hm (mul_pos (show 0 < ((r-2*i:ℕ):ℝ)+1 by positivity) hq) hS.center hS.center
    (raised_lo_rate (by omega) hs hr ht) (raw_hi_rate (by omega) (by omega) ht) ?_
  refine five_drop_cross (by positivity) ?_ hq.le ?_ (five_drop_nn s (t+2))
  · exact_mod_cast (show r-2*i ≤ r-i by omega)
  apply (score_lift_rate hp hs (by omega : r-2*i-1 ≤ s) (t+2)).trans
  have hg := score_rate_gates hp s (r-2*i-1) 1 (t+2)
  rw [Nat.sub_add_cancel (show 1 ≤ r-2*i by omega)] at hg
  exact hg.trans (rate_pair h₀ _ _ _)

theorem diagonal (h₀ : 5 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) (hw : r ≤ s+1)
    (ht : n=sliceStart p s r i a+t) :
    let S := raisedRaw p s n r i a
    S.lo*S.hi ≤ fiveDrop s t*S.mid^2 := by
  have hS := raised_sound (by omega : 1 ≤ p) hs hr hw n i a
  dsimp only
  by_cases hl : 0 < (raisedRaw p s n r i a).lo
  · by_cases hu : 0 < (raisedRaw p s n r i a).hi
    · have hi := ((raised_lower (by omega : 2 ≤ p) hs hr).mp hl).1
      have hx := ((raised_upper (by omega : 2 ≤ p)).mp hu).2
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [show t=b+2 by omega]
      exact diagonal_active h₀ hs hi hw (by omega)
    rw [le_antisymm (le_of_not_gt hu) hS.upper,mul_zero]
    exact mul_nonneg (five_drop_nn _ _) (sq_nonneg _)
  rw [le_antisymm (le_of_not_gt hl) hS.lower,zero_mul]
  exact mul_nonneg (five_drop_nn _ _) (sq_nonneg _)

end SixWindow

end Patterns.Weighted.AxisFlow
