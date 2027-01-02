import Patterns.AxisFlowPackFiveConesFirst
import Patterns.AxisFlowPackFiveConesMiddle
import Mathlib.Tactic.Convert

/-!
# Joining the first five cones

Write the residual length as 5d and the smaller hit count as
b+4d. Each comparison splits a nonnegative quadrant along a ray.
Equality can be included on either side.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {e : ℕ} {a b c d : ℝ}

theorem cones01_02 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+2*d) (b+2*c+4*d) c (5*d) := by
  rcases le_total (4*d) a with h|h
  · convert cone01 he (show 0 ≤ a-4*d by linarith only [h]) hb hc hd using 1
    all_goals ring
  · convert cone02 he
      (show 0 ≤ a/4 by positivity) hb hc (show 0 ≤ d-a/4 by linarith only [h]) using 1
    all_goals ring

theorem cones03_04 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+4*c+2*d) (2*b+4*d) (b+c) (5*d) := by
  rcases le_total (4*d) a with h|h
  · convert cone03 he (show 0 ≤ a-4*d by linarith only [h]) hb hc hd using 1
    all_goals ring
  · convert cone04 he
      (show 0 ≤ a/4 by positivity) hb hc (show 0 ≤ d-a/4 by linarith only [h]) using 1
    all_goals ring

theorem cones03_05 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+2*d) (2*b+4*d) (b+c) (5*d) := by
  rcases le_total (4*c) a with h|h
  · convert cones03_04 he (show 0 ≤ a-4*c by linarith only [h]) hb hc hd using 1
    all_goals ring
  · convert cone05 he
      (show 0 ≤ a/4 by positivity) hb (show 0 ≤ c-a/4 by linarith only [h]) hd using 1
    all_goals ring

theorem cones01_05 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+2*d) (b+4*d) c (5*d) := by
  rcases le_total (2*c) b with h|h
  · convert cones01_02 he ha (show 0 ≤ b-2*c by linarith only [h]) hc hd using 1
    all_goals ring
  · convert cones03_05 he ha
      (show 0 ≤ b/2 by positivity) (show 0 ≤ c-b/2 by linarith only [h]) hd using 1
    all_goals ring

end FiveCheck
end Patterns.Weighted.AxisFlow
