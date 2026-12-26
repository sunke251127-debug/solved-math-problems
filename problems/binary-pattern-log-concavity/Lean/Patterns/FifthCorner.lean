import Patterns.FifthSlope
import Patterns.FifthValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Every switch is a corner of the optimal value

The difference of the adjacent branches has strictly negative
derivative with respect to z at its zero. A differentiable lower
envelope touching both branches would have to agree with both slopes.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Filter Topology

variable {z : ℝ}

@[local fun_prop] private theorem left_diff (x : ℝ) :
    Differentiable ℝ (left x) := by unfold left; fun_prop

@[local fun_prop] private theorem center_diff (x : ℝ) :
    Differentiable ℝ (center x) := by unfold center; fun_prop

@[local fun_prop] private theorem right_diff (x : ℝ) :
    Differentiable ℝ (right x) := by unfold right; fun_prop

theorem G_diff (hz : 0 ≤ z) (x : ℕ) : DifferentiableAt ℝ (fun w => G w x) z := by
  have h := center_pos hz x
  unfold G
  fun_prop (disch := positivity)

private theorem multiplier_diff (hz : 0 < z) (x : ℕ) :
    DifferentiableAt ℝ (multiplier x) z := by
  have h := center_pos hz.le x
  have h' := center_pos hz.le (x+1)
  push_cast at h'
  unfold multiplier
  fun_prop (disch := positivity)

theorem transversal (i : ℕ) :
    deriv (fun w => G w (i+12)) (switch i) <
      deriv (fun w => G w (i+13)) (switch i) := by
  let z := switch i
  let x := i+12
  have hz : 0 < z := (switch_spec i).1
  have hr : R x (1/z) = 0 := (switch_spec i).2
  have hm := (difference hz x).1
  have hd := multiplier_diff hz x
  have hu : 0 < 1/z := by positivity
  have hp := (simple (show (0:ℝ) < x by unfold x; positivity) hu.le hr).2
  have hinv : HasDerivAt (fun y : ℝ => 1/y) (-(z^2)⁻¹) z := by
    simpa only [one_div] using hasDerivAt_inv hz.ne'
  have hR : HasDerivAt (R x) (deriv (R x) (1/z)) (1/z) :=
    (Horner.weight_diff rows x (1/z)).hasDerivAt
  have he : (fun y => G y x - G y (x+1)) =ᶠ[𝓝 z]
      (fun y => multiplier x y * R x (1/y)) := by
    filter_upwards [lt_mem_nhds hz] with y hy
    exact (difference hy x).2
  have h := (hd.hasDerivAt.mul (hR.comp z hinv)).congr_of_eventuallyEq he
  have hs := ((G_diff hz.le x).hasDerivAt.sub (G_diff hz.le (x+1)).hasDerivAt).unique h
  change deriv (fun w => G w x) z < deriv (fun w => G w (x+1)) z
  rw [← sub_neg, hs]
  simp only [Function.comp_apply,hr,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg hp (neg_neg_of_pos (by positivity)))

private theorem tangent (hz : 0 < z) {x : ℕ} (hx : value z = G z x)
    (hd : DifferentiableAt ℝ value z) :
    deriv (fun w => G w x) z = deriv value z := by
  have hm : IsLocalMin (fun w => G w x - value w) z := by
    filter_upwards [lt_mem_nhds hz] with w hw
    simpa only [hx,sub_self,sub_nonneg] using (sub_nonneg.mpr (value_le hw.le x))
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    ((G_diff hz.le x).hasDerivAt.sub hd.hasDerivAt))

theorem corner (i : ℕ) : ¬DifferentiableAt ℝ value (switch i) := by
  intro hd
  obtain ⟨hl,hr⟩ := value_switch i
  have hz := (switch_spec i).1
  exact (transversal i).ne ((tangent hz hl hd).trans (tangent hz hr hd).symm)

end Patterns.Weighted.Fifth.Steps
