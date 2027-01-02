import Patterns.RayDerivatives
import Patterns.RayTail

/-!
# Uniform comparison when the first retained odd score is at most P

The first quotient is nonnegative for every positive inverse activity.
If it vanishes at the corner, the second quotient is strictly positive
there. These two signs give strict comparison in a full rectangle.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint Filter Topology

variable {P K : ℕ} {t : ℝ} {c : Center}

theorem first_nonnegative (hb : c.base = true) (hs : c.start = true)
    (ho : c.k%2 = 1) (hk : c.k ≤ c.p) (ht : 0 < t) :
    0 ≤ (compactGap c).step.val t 0 := by
  have hz : 0 ≤ 1/t := by positivity
  let w := c.atWeight (1/t) hz
  have hp := coeff_pos_of_le c.hp c.hk hk hz
  have hw := word_tail w hb hs (P:=c.p) rfl (z:=1/t) rfl ho
  have he : 0 < entryAt c t 0 c.k := by
    rw [entry_eval c ht]
    exact mul_pos (by positivity) (count_pos c hz _)
  have hl : Tendsto (fun n : ℕ => entryAt c t (1/n) c.k) atTop
      (𝓝 (entryAt c t 0 c.k)) :=
    ((continuous_pair (entryForm c c.k)).tendsto (t,0)).comp (approach t)
  apply ge_of_tendsto (step_limit _ (regular c he.ne'))
  filter_upwards [hw,hl.eventually_const_lt he,eventually_ge_atTop (lengthBound c)]
    with n h h' hn
  have hh : Low.oddGap c.k ((1/t)/(c.p:ℝ)^2) < trial c (1/t) n := h.2.1 hp
  rw [(trial_at c ht hn h').2,odd_at c hb hs ho ht]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hh.le ht.le))

theorem initial_quotient (hb : c.base = true) (hs : c.start = true)
    (ho : c.k%2 = 1) (hk : c.k ≤ c.p) :
    ∀ᶠ x in around 0, 0 < x.1 → 0 < (compactGap c).step.val x.1 (1/x.2) := by
  have he := (compactGap c).step_nonzero (regular_zero c)
  rcases hk.eq_or_lt with h|h
  · have ht := (compactGap c).step.step.joint ((compactGap c).step.step_nonzero he)
    filter_upwards [ht.eventually_const_lt (second_positive c hb hs ho h),
      (compactGap c).step.rescale he] with x hi hx hp
    have hh : 0 < (x.2:ℝ)*((compactGap c).step.val x.1 (1/x.2) -
        (compactGap c).step.val x.1 0) := by rw [hx]; exact hi
    exact (first_nonnegative hb hs ho hk hp).trans_lt
      (sub_pos.mp (pos_of_mul_pos_right hh (by positivity)))
  have h₀ : 0 < (compactGap c).step.val 0 0 := by
    rw [first_origin c hb hs ho]
    exact mul_pos (rate_pos c.hp _) (sub_pos.mpr (by exact_mod_cast h))
  filter_upwards [((compactGap c).step.joint he).eventually_const_lt h₀] with _ hx _
  exact hx

theorem main_tail (h : Main P K c) (hj : firstOddAtLeast K ≤ P) :
    ∀ᶠ x in around 0, 0 < x.1 →
      reference P K (1/x.1) < trial c (1/x.1) x.2 := by
  have ho : c.k%2 = 1 := by rw [h.2.2.2,firstOddAtLeast_odd]
  have hk : c.k ≤ c.p := by rw [h.2.2.2,h.2.2.1]; exact hj
  filter_upwards [Ray.supported c,initial_quotient h.1 h.2.1 ho hk,
    (compactGap c).rescale (regular_zero c)] with x hx he hs ht
  have hh : 0 < (x.2:ℝ)*((compactGap c).val x.1 (1/x.2) -
      (compactGap c).val x.1 0) := by rw [hs]; exact he ht
  have hp := (reference_bound h ht).trans_lt (sub_pos.mp (pos_of_mul_pos_right hh (by positivity)))
  rw [(hx ht).2] at hp
  exact lt_of_mul_lt_mul_left hp ht.le

end Patterns.Weighted.Ray
