import Patterns.AxisFlowPackFiveJoinLeft
import Patterns.AxisFlowPackFiveConesLast

/-!
# Joining the remaining six cones

When the smaller hit count is below four fifths of the length,
write it as 4b and the length as 5b+5d. The last comparison joins
these two regions and covers 2t ≤ 5(q−1).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {e : ℕ} {a b c d : ℝ}

theorem cones06_07 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+2*b+4*c+2*d) (4*b) c (5*b+d) := by
  rcases le_total (16*b) a with h|h
  · convert cone06 he (show 0 ≤ a-16*b by linarith only [h]) hb hc hd using 1
    all_goals ring
  · convert cone07 he
      (show 0 ≤ a/16 by positivity) (show 0 ≤ b-a/16 by linarith only [h]) hc hd using 1
    all_goals ring

theorem cones08_09 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (4*a+2*b+2*d) (4*b) (a+c) (5*b+d) := by
  rcases le_total d c with h|h
  · convert cone08 he ha hb (show 0 ≤ c-d by linarith only [h]) hd using 1
    all_goals ring
  · convert cone09 he ha hb hc (show 0 ≤ d-c by linarith only [h]) using 1
    all_goals ring

theorem cones06_09 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+2*b+2*d) (4*b) c (5*b+d) := by
  rcases le_total (4*c) a with h|h
  · convert cones06_07 he (show 0 ≤ a-4*c by linarith only [h]) hb hc hd using 1
    all_goals ring
  · convert cones08_09 he
      (show 0 ≤ a/4 by positivity) hb (show 0 ≤ c-a/4 by linarith only [h]) hd using 1
    all_goals ring

theorem cones10_11 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (2*a+2*b+2*d) (4*b) c (a+5*b+5*d) := by
  rcases le_total c a with h|h
  · convert cone10 he (show 0 ≤ a-c by linarith only [h]) hb hc hd using 1
    all_goals ring
  · convert cone11 he ha hb (show 0 ≤ c-a by linarith only [h]) hd using 1
    all_goals ring

theorem cones06_11 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+2*b+2*d) (4*b) c (5*b+5*d) := by
  rcases le_total (8*d) a with h|h
  · convert cones06_09 he
      (show 0 ≤ a-8*d by linarith only [h]) hb hc (show 0 ≤ 5*d by positivity) using 1
    all_goals ring
  · convert cones10_11 he
      (show 0 ≤ 5*a/8 by positivity) hb hc (show 0 ≤ d-a/8 by linarith only [h]) using 1
    all_goals ring

theorem cones (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+2*d) b c (5*d) := by
  rcases le_total (4*d) b with h|h
  · convert cones01_05 he ha (show 0 ≤ b-4*d by linarith only [h]) hc hd using 1
    all_goals ring
  · convert cones06_11 he ha
      (show 0 ≤ b/4 by positivity) hc (show 0 ≤ d-b/4 by linarith only [h]) using 1
    all_goals ring

end FiveCheck
end Patterns.Weighted.AxisFlow
