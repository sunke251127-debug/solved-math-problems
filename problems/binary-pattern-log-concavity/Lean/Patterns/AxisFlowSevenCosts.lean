import Patterns.AxisFlowSevenLeads

/-!
# All three forward bounds fit the same budget

The middle and late checks cover complementary time ranges.
The lower bound on the rate switches at eight times t+5 equal
to nine times the total number of parts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem costs (hk : 4 ≤ s) (hq : 1 ≤ q) (hs : q+1 ≤ s) (hd : 1 ≤ d) (t : ℕ) :
    Cost s q t d (lead s q t d) := by
  have hx : (5:ℝ) ≤ (s:ℝ)+q := by exact_mod_cast (show 5 ≤ s+q by omega)
  have hp : 0 < (s:ℝ)+q-1 := by linarith only [hx]
  have ht := Nat.cast_nonneg (α:=ℝ) t
  unfold lead
  by_cases hu : d=1
  · subst d
    rw [if_pos rfl,Cost,unitLead,Nat.cast_one]
    have he := unit_valid hx ht
    unfold unitTest at he
    refine clear (by positivity) (by positivity) (by norm_num) ht
      (global_rate hq hs t) ?_
    simpa only [mul_one] using he
  have hh : (10:ℝ) ≤ 5*d := by exact_mod_cast (show 10 ≤ 5*d by omega)
  rw [if_neg hu]
  by_cases he : t+5*d ≤ s+q
  · rw [if_pos he,Cost,earlyLead]
    have hr := wide_rate hq hs (show 8*(t+5) ≤ 9*(s+q) by omega)
    exact clear (by positivity) (by positivity) (by norm_num) ht hr
      (early_valid ht hh (by exact_mod_cast he : (t:ℝ)+5*d ≤ (s:ℝ)+q))
  rw [if_neg he,Cost,lateLead]
  by_cases hw : 8*(t+5) ≤ 9*(s+q)
  · have hl : (s:ℝ)+q+1 ≤ (t:ℝ)+5*d := by
      exact_mod_cast (show s+q+1 ≤ t+5*d by omega)
    exact clear (by positivity) (by positivity) (by norm_num) ht
      (wide_rate hq hs hw) (middle_valid hx ht hh hl)
  have hl : 9*((s:ℝ)+q-5) ≤ 8*t := by
    linarith only [show 9*((s:ℝ)+q) ≤ 8*((t:ℝ)+5) by
      exact_mod_cast (show 9*(s+q) ≤ 8*(t+5) by omega)]
  exact clear (by positivity) (by positivity) (by norm_num) ht
    (global_rate hq hs t) (late_valid hx hh hl)

end Seven

end Patterns.Weighted.AxisFlow
