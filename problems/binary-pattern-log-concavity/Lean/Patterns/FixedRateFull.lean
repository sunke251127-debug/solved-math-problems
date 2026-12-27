import Patterns.FixedRateLong
import Patterns.RatioThree

/-!
# The normalized limit at a center of full degree

Reverse the activity in the three rows. At a full center the
reversed middle value is positive at zero. An even row has
limit zero. An odd one is bounded by a single value of shape.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Joint Ratio Filter Topology

variable {c : Center}

def HasRate (c : Center) (u : ℝ) :=
  Tendsto (fun z : ℝ => -c.gap z / z) atTop (𝓝 u)

theorem full_limit (hn : needed c ≤ c.n) : HasRate c (-extended c 0) := by
  have hb := (needed_iff c).mp hn
  have ht : Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hg := (extended_continuous c hb).tendsto.comp ht
  have hi := ((entry_continuous c c.k).tendsto 0).comp ht
  apply hg.neg.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hi.eventually_const_lt hb] with z hz hu
  change -extended c (1/z) = -c.gap z / z
  rw [extended_eval c (by positivity) hu,one_div_one_div]
  ring

theorem smaller (c : Center) :
    0 ≤ (0:ℝ) ∧ ∃ r : ℝ, 1 < r ∧ ((c.k:ℝ)+2)*0 < shape c.p r := by
  refine ⟨le_rfl,2,by norm_num,?_⟩
  rw [mul_zero]
  exact shape_pos (by norm_num) c.hp

theorem full (c : Center) :
    0 ≤ -extended c 0 ∧ ∃ r : ℝ, 1 < r ∧ ((c.k:ℝ)+2)*(-extended c 0) < shape c.p r := by
  by_cases he : (c.k+rowShift c)%2 = 0
  · rw [even_scaled c he,neg_zero]
    exact smaller c
  let m := (c.k+rowShift c)/2
  have hr : c.k+rowShift c=2*m+1 := by unfold m; omega
  rw [odd_scaled c hr,neg_neg]
  by_cases hn : c.n < offset c+(m+1)*c.p+(c.k+degreeShift c)+1
  · rw [right_entry c hr,shift_zero (by omega),mul_zero,zero_div]
    exact smaller c
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  obtain ⟨hl,hm,hu⟩ := Ratio.three c hr rfl hd
  rw [hl,hm,hu]
  have hk := c.hk
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  have hh := leading_shape c.hp (show c.k ≤ 2*m+1 by omega)
    (show c.k+degreeShift c ≤ c.k+1 by omega) (by omega) d
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (boundary c))
      (LongPattern.shift_nonnegative c.n (c.k+degreeShift c) (offset c+m*c.p)))
  refine ⟨by positivity,_,one_lt_step
    (show 0 < (d:ℝ)+1+c.p by positivity)
    (show 0 < ((c.k+degreeShift c:ℕ):ℝ)+1 by positivity),?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp hh

end Patterns.Weighted.FixedRate
