import Patterns.FixedRateCap

/-!
# Including the endpoint of the shape curve

Cancel r−1 against the geometric sum before sending r
down to one. This gives the lower bound 4/P² on the
supremum over r>1 without assuming an interior optimizer.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Finset Filter Topology

variable {P : ℕ} {r : ℝ} {c : Center}

def geometric (P : ℕ) (r : ℝ) := ∑ i ∈ range P, r^i

theorem geometric_mul (P : ℕ) (r : ℝ) : (r-1)*geometric P r = r^P-1 := by
  induction P with
  | zero => simp [geometric]
  | succ P ih =>
    rw [geometric,sum_range_succ,mul_add,pow_succ]
    unfold geometric at ih
    rw [ih]
    ring

theorem shape_eq (hp : 2 ≤ P) (hr : 1 < r) :
    shape P r = 4*r^P/(geometric P r)^2 := by
  have h := zero_lt_one.trans hr
  have he := sub_pos.mpr (pow_gt hr (by omega : 1 ≤ P))
  have hg : geometric P r ≠ 0 := by
    intro hg
    have hi := geometric_mul P r
    rw [hg,mul_zero] at hi
    exact he.ne hi
  rw [shape,Ratio.spread_eq (by positivity),div_div_eq_mul_div,
    div_eq_div_iff (sq_pos_of_pos he).ne' (pow_ne_zero _ hg),← geometric_mul P r]
  ring

theorem endpoint (hp : 2 ≤ P) : 4/(P:ℝ)^2 ≤ cap P := by
  let a := fun t : ℝ => 1+1/t
  have h : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add h
  have hg : Tendsto (fun t => geometric P (a t)) atTop (𝓝 (P:ℝ)) := by
    simpa [geometric] using tendsto_finset_sum (range P) (fun i _ => ha.pow i)
  have hP : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hf := ((ha.pow P).const_mul 4).div (hg.pow 2) (by positivity)
  rw [one_pow,mul_one] at hf
  apply le_of_tendsto hf
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hr : 1 < a t := lt_add_of_pos_right _ (by positivity)
  rw [Pi.div_apply,← shape_eq hp hr]
  exact shape_le hp hr

theorem short_lt (hp : 2 ≤ P) (hc : P ≤ c.p) (he : normalized c < 4/(c.p:ℝ)^2) :
    normalized c < cap P := by
  apply he.trans_le
  apply le_trans _ (endpoint hp)
  have h : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ h.le (by exact_mod_cast hc) 2)

end Patterns.Weighted.FixedRate
