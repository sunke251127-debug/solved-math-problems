import Patterns.AxisFlowPackSixLater

/-!
# Coverage of the width-six polynomial checks

In the early range split according to which coordinate
supplies the time and separation. In the later range use
t ≤ 3x first, then cover the two remaining integer times.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {e : ℕ} {a b c d : ℝ}

namespace SixCheck

theorem early (he : e ≤ 3) (hx : 0 ≤ a) (hy : 0 ≤ b) (hz : 0 ≤ c) (ht : 0 ≤ d)
    (hu : d+2*c ≤ 2*(a+b)) : region true e a b c d := by
  rcases le_total (d+2*c) (2*a) with h|h
  · rcases le_total (d+c) a with hm|hm
    · rcases le_total d (4*b) with hs|hs
      · convert cone1 he (show 0 ≤ a-c-d by linarith only [hm])
          (show 0 ≤ b-d/4 by linarith only [hs]) hz (show 0 ≤ d/4 by positivity) using 1
        all_goals ring
      convert cone2 he (show 0 ≤ a-c-d by linarith only [hm]) hy hz
        (show 0 ≤ d-4*b by linarith only [hs]) using 1
      all_goals ring
    have hd : 0 ≤ d+c-a := sub_nonneg.mpr hm
    rcases le_total (2*a-2*c-d) (4*b) with hs|hs
    · convert cone3 he (show 0 ≤ (2*a-2*c-d)/4 by linarith only [h])
        (show 0 ≤ b-(2*a-2*c-d)/4 by linarith only [hs]) hz hd using 1
      all_goals ring
    convert cone4 he (show 0 ≤ 2*a-2*c-d-4*b by linarith only [hs]) hy hz hd using 1
    all_goals ring
  rcases le_total c a with hm|hm
  · convert cone5 he (show 0 ≤ b-(d/2-(a-c)) by linarith only [hu]) hz
      (sub_nonneg.mpr hm) (show 0 ≤ d/2-(a-c) by linarith only [h]) using 1
    all_goals ring
  convert cone6 he (show 0 ≤ b-(c-a)-d/2 by linarith only [hu]) hx (sub_nonneg.mpr hm)
    (show 0 ≤ d/2 by positivity) using 1
  all_goals ring

theorem late (he : e ≤ 3) (hy : 0 ≤ b) (hz : 0 ≤ c) (ht : 0 ≤ d)
    (hu : 2*(a+b) ≤ d+2*c) (hl : d ≤ 3*a) : region false e a b c d := by
  have hx : 0 ≤ a-d/3 := by linarith only [hl]
  rcases le_total (a-d/3+b) c with hm|hm
  · convert cone7 he (sub_nonneg.mpr hm) (show 0 ≤ d/3 by positivity) hx hy using 1
    all_goals ring
  rcases le_total (a-d/3) c with hs|hs
  · convert cone8 he (show 0 ≤ d/3-2*(b-(c-(a-d/3))) by linarith only [hu])
      hx (sub_nonneg.mpr hs) (show 0 ≤ b-(c-(a-d/3)) by linarith only [hm]) using 1
    all_goals ring
  convert cone9 he (show 0 ≤ d-2*a+2*c-2*b by linarith only [hu])
    hz (show 0 ≤ 3*a-3*c-d by linarith only [hs]) hy using 1
  all_goals ring

theorem covered {x y z t : ℕ} (he : e ≤ 3) (ht : t ≤ 3*x+2) :
    region false e x y z t ∨
      t+2*z+1 ≤ 2*(x+y) ∧ region true e x y z t := by
  have hx := Nat.cast_nonneg (α:=ℝ) x
  have hy := Nat.cast_nonneg (α:=ℝ) y
  have hz := Nat.cast_nonneg (α:=ℝ) z
  have hv := Nat.cast_nonneg (α:=ℝ) t
  rcases le_or_gt t (3*x) with hh|hh
  · by_cases hu : t+2*z+1 ≤ 2*(x+y)
    · exact .inr ⟨hu,early he hx hy hz hv
        (by exact_mod_cast (show t+2*z ≤ 2*(x+y) by omega))⟩
    exact .inl (late he hy hz hv (by exact_mod_cast (show 2*(x+y) ≤ t+2*z by omega))
      (by exact_mod_cast hh))
  left
  rcases (show t=3*x+1 ∨ t=3*x+2 by omega) with rfl|rfl
  · push_cast
    exact strip1 he hx hy hz
  push_cast
  exact strip2 he hx hy hz

end SixCheck

end Patterns.Weighted.AxisFlow
