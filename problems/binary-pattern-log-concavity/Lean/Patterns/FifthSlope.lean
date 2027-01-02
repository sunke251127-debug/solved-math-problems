import Patterns.FifthRows
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The two partial derivatives at a crossing

The positive linear term of the first row bounds the slope in u
from below. The remaining rows, evaluated at a positive root, give
a strictly negative upper bound on the slope in x.
-/

noncomputable section
namespace Patterns.Weighted.Fifth
open Set Filter Topology

namespace Horner

variable {x u : ℝ} {a b : Row} {s : List Row}

theorem length_diff (s : List Row) (u : ℝ) : Differentiable ℝ (fun x => sum s x u) := by
  induction s with
  | nil => exact differentiable_const _
  | cons a s ih => exact (differentiable_const _).add (differentiable_id.mul ih)

theorem weight_diff (s : List Row) (x : ℝ) : Differentiable ℝ (sum s x) := by
  induction s with
  | nil => exact differentiable_const _
  | cons a s ih =>
    have ha : Differentiable ℝ (eval a) := by unfold eval; fun_prop
    exact ha.add ((differentiable_const _).mul ih)

theorem weight_slope (s : List Row) (ha : 0 < a.b) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    0 < deriv (sum (a::s) x) u := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp
    ((weight_diff (a::s) x u).hasDerivAt)).2
  refine lt_of_lt_of_le (show 0 < (a.b:ℝ) by exact_mod_cast ha) (ge_of_tendsto h ?_)
  filter_upwards [self_mem_nhdsWithin] with v hv
  have huv : u < v := hv
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr huv)]
  have ht := mul_le_mul_of_nonneg_left (sum_mono s hx hu (hu.trans huv.le) huv.le) hx
  change (a.b:ℝ)*(v-u) ≤ eval a v + x*sum s x v - (eval a u + x*sum s x u)
  unfold eval
  rw [le_sub_iff_add_le, ← add_assoc, ← add_assoc,
    show (a.b:ℝ)*(v-u) + (a.a+a.b*u) = a.a+a.b*v by ring]
  exact add_le_add (add_le_add le_rfl (by gcongr)) ht

theorem length_slope (hl : Linked u a (b::s)) (ha : 0 < eval a u)
    (hx : 0 < x) (h : sum (a::b::s) x u ≤ 0) :
    deriv (fun y => sum (a::b::s) y u) x < 0 := by
  have ht : sum (b::s) x u < 0 := lt_of_not_ge fun e => h.not_gt
    (add_pos_of_pos_of_nonneg ha (mul_nonneg hx.le e))
  have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp
    ((length_diff (a::b::s) u x).hasDerivAt)).2
  refine lt_of_le_of_lt (le_of_tendsto hd ?_) ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hxy : x < y := hy
  have hy' := mul_le_mul_of_nonneg_left (propagate hl.2 hx hxy ht.le) (hx.trans hxy).le
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hxy)]
  change eval a u + y*sum (b::s) y u - (eval a u + x*sum (b::s) x u) ≤ _
  linarith only [hy']

end Horner

namespace Steps
open Horner

theorem simple {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (h : R x u = 0) :
    deriv (fun y => R y u) x < 0 ∧ 0 < deriv (R x) u := by
  have hp : 0 < eval r0 0 := by norm_num [eval,r0]
  have hl : Linked u r0 (r1::rows.tail.tail) := chain hu
  exact ⟨length_slope hl (hp.trans_le (eval_mono r0 (by simp) hu hu)) hx h.le,
    weight_slope (a:=r0) rows.tail (by decide) hx.le hu⟩

end Steps
end Patterns.Weighted.Fifth
