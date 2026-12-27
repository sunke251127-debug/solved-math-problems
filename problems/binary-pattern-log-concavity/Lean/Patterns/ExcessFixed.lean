import Patterns.ExcessUniform
import Patterns.ExcessParameter

/-!
# Actual word sequences at fixed excess

The row index and degree index are each within one of the
central score regardless of orientation. A single boundary bit
and the excess suffice to identify the limiting loss.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Axis Joint Filter Topology

variable {c : ℕ → Center} {z : ℕ → ℝ} {m : ℕ} {e : Bool}

theorem rows_near (c : ℕ → Center) :
    Near (fun i => (c i).k) (fun i => R (c i) (c i).k) := by
  refine ⟨1,fun i => ?_⟩
  change R (c i) (c i).k ≤ (c i).k+1 ∧ (c i).k ≤ R (c i) (c i).k+1
  unfold R rowShift
  split <;> omega

theorem degrees_near (c : ℕ → Center) :
    Near (fun i => (c i).k) (fun i => S (c i) (c i).k) := by
  refine ⟨1,fun i => ?_⟩
  change S (c i) (c i).k ≤ (c i).k+1 ∧ (c i).k ≤ S (c i) (c i).k+1
  unfold S degreeShift
  split <;> omega

theorem coord_iff (hz : ∀ i, 0 < z i) (c : ℕ → Center) :
    Tendsto (fun i => parameter (c i) (z i)) atTop (𝓝 0) ↔
      Tendsto (fun i => ((c i).k:ℝ)/z i) atTop (𝓝 0) := by
  constructor
  · intro h
    have hu := (tendsto_const_nhds (x:=(4:ℝ))).mul (h.pow 2)
    rw [zero_pow (by decide),mul_zero] at hu
    exact hu.congr' (Eventually.of_forall fun i => square (c i) (hz i))
  intro h
  have hu := h.div_const 4
  rw [zero_div] at hu
  have hw := (Real.continuous_sqrt.tendsto 0).comp hu
  rw [Real.sqrt_zero] at hw
  apply hw.congr'
  filter_upwards with i
  change Real.sqrt ((((c i).k:ℝ)/z i)/4) = _
  rw [← square (c i) (hz i),mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),
    Real.sqrt_sq (param_pos _ (hz i)).le]

theorem fixed_eq (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, edge (c i)=e)
    (hm : 3 ≤ m) (ha : ∀ i, excess (c i)=m) :
    (fun i => loss (c i) (z i)) =ᶠ[atTop]
      rates e m (fun i => (c i).k) (fun i => R (c i) (c i).k)
        (fun i => S (c i) (c i).k) (fun i => parameter (c i) (z i)) := by
  filter_upwards [hk.eventually (eventually_gt_atTop (m+4))] with i hi
  rw [scaling (hp i) (hz i) (ha i) hm hi,he]
  rfl

theorem fixed_iff (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, edge (c i)=e)
    (hm : 3 ≤ m) (ha : ∀ i, excess (c i)=m) :
    Tendsto (fun i => loss (c i) (z i)) atTop (𝓝 (HermiteRate.peak e)) ↔
      HermiteRate.special e m ∧ Tendsto (fun i => ((c i).k:ℝ)/z i) atTop (𝓝 0) := by
  rw [tendsto_congr' (fixed_eq hk hp hz he hm ha),← coord_iff hz c]
  exact optimal_iff hk (rows_near c) (degrees_near c) (fun i => param_pos _ (hz i)) hm

end Patterns.Weighted.Excess
