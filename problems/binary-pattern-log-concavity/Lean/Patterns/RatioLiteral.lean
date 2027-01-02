import Patterns.RatioReverse
import Patterns.SlopeAsymptote

/-!
# A finite gap divided by the activity

At t=1/z the comparison is exact if the middle count is positive.
If the reversed middle row is positive at zero, continuity extends
this comparison to the limit of the scaled gap.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Axis Joint Filter Topology

variable (c : Center) {P K : ℕ} {t : ℝ}

def entryAt (t : ℝ) (i : ℕ) :=
  rev c.p (boundary c) (i+degreeShift c) c.n t (i+rowShift c) (offset c)

theorem entry_continuous (i : ℕ) : Continuous (fun t => entryAt c t i) :=
  rev_continuous _ _ _ _ _ _

theorem entry_eval (ht : 0 < t) (i : ℕ) :
    entryAt c t i = t^((i+rowShift c)/2) * c.row (1/t) i := by
  let w := c.atWeight (1/t) (by positivity)
  have hb : w.model.boundary = boundary c := by
    by_cases h : c.base = c.start <;> simp [w,Family.model,Center.atWeight,boundary,h]
  change _ = _ * w.words c.n i
  rw [entryAt,rev_eval w.model hb ht rfl,w.words_eq_entry c.n i c.hn]
  rfl

def extended (t : ℝ) :=
  ((c.k:ℝ)+1)*t - ((c.k:ℝ)+1)*Ray.factor c t*entryAt c t (c.k-1)*entryAt c t (c.k+1) /
    entryAt c t c.k^2

theorem extended_eval (ht : 0 < t) (hb : 0 < entryAt c t c.k) :
    extended c t = t * c.gap (1/t) := by
  rw [entry_eval c ht] at hb
  have he := pos_of_mul_pos_right hb (by positivity)
  rw [extended,entry_eval c ht,entry_eval c ht,entry_eval c ht,
    Ray.cancel_power _ _ _ _ _ (by positivity) he.ne' (Ray.balance c t),Center.gap]
  ring

theorem extended_continuous (hb : 0 < entryAt c 0 c.k) :
    ContinuousAt (extended c) 0 := by
  have he : Continuous (Ray.factor c) := by
    change Continuous (fun t : ℝ => if (c.k+rowShift c)%2 = 0 then t^2 else 1)
    by_cases h : (c.k+rowShift c)%2 = 0
    · simp only [if_pos h]
      exact continuous_id.pow 2
    simp only [if_neg h]
    exact continuous_const
  have h₁ := entry_continuous c (c.k-1)
  have h₂ := entry_continuous c c.k
  have h₃ := entry_continuous c (c.k+1)
  exact (continuous_const.mul continuous_id).continuousAt.sub
    ((((continuous_const.mul he).mul h₁).mul h₃).continuousAt.div
      (h₂.pow 2).continuousAt (pow_ne_zero 2 hb.ne'))

theorem eventual (hp : 1 ≤ P) (K : ℕ) (hb : 0 < entryAt c 0 c.k)
    (he : -Ray.rate P (firstOddAtLeast K) < extended c 0) :
    ∀ᶠ z : ℝ in atTop, reference P K z < c.gap z := by
  let j := firstOddAtLeast K
  have ht : Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hf : Tendsto (fun z : ℝ => Slope.intercept P j*(1/z) - Ray.rate P j)
      atTop (𝓝 (-Ray.rate P j)) := by
    simpa only [mul_zero,zero_sub] using
      ((tendsto_const_nhds (x:=Slope.intercept P j)).mul ht).sub
        (tendsto_const_nhds (x:=Ray.rate P j))
  have hg := (extended_continuous c hb).tendsto.comp ht
  have hi := ((entry_continuous c c.k).tendsto 0).comp ht
  filter_upwards [eventually_gt_atTop (0:ℝ),hi.eventually_const_lt hb,
    hf.eventually_lt hg he] with z hz hz' hl
  change Slope.intercept P j*(1/z) - Ray.rate P j < extended c (1/z) at hl
  rw [extended_eval c (by positivity) hz',one_div_one_div] at hl
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1/z)
  have ha := mul_le_mul_of_nonneg_left (Slope.parallel hp K hz.le)
    (by positivity : 0 ≤ 1/z)
  have hx : 1/z*(Ray.rate P j*z) = Ray.rate P j := by field_simp
  rw [mul_add,hx] at ha
  linarith only [ha,hl]

end Patterns.Weighted.Ratio
