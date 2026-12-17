import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An increasing ratio on the open unit interval, proved by the mean value
theorem. It will be used at two different arguments of each critical root. -/

noncomputable section
namespace Patterns.Weighted.Eventual
open Set

def logRatio (x : ℝ) := Real.log ((1+x)/(1-x))
def quotient (x : ℝ) := logRatio x / x

private theorem logRatio_deriv {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt logRatio (2/(1-x^2)) x := by
  have hp : 0 < 1+x := by linarith
  have hm : 0 < 1-x := by linarith
  have hh : 0 < 1-x^2 := by nlinarith
  have hc := hasDerivAt_const x (1:ℝ)
  have hi := hasDerivAt_id' x
  have h := ((hc.add hi).div (hc.sub hi) hm.ne').log (div_pos hp hm).ne'
  unfold logRatio
  convert h using 1
  simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply]
  field_simp
  ring

theorem logRatio_pos {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < logRatio x :=
  Real.log_pos ((one_lt_div (by linarith : 0 < 1-x)).mpr (by linarith))

theorem quotient_pos {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < quotient x :=
  div_pos (logRatio_pos hx hu) hx

private theorem logRatio_upper {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    logRatio x / x < 2/(1-x^2) := by
  obtain ⟨c,⟨hc,hc'⟩,he⟩ :=
    exists_hasDerivAt_eq_slope logRatio (fun y => 2/(1-y^2)) hx
      (fun _ h => (logRatio_deriv h.1 (h.2.trans_lt hu)).continuousAt.continuousWithinAt)
      (fun _ h => logRatio_deriv h.1.le (h.2.trans hu))
  rw [show logRatio 0 = 0 by simp [logRatio],sub_zero,sub_zero] at he
  rw [← he]
  exact div_lt_div_of_pos_left (by norm_num) (by nlinarith) (by nlinarith)

theorem quotient_strict : StrictMonoOn quotient (Ioo 0 1) := by
  have hd (x : ℝ) (h : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt quotient ((2/(1-x^2)*x-logRatio x*1)/x^2) x :=
    (logRatio_deriv h.1.le h.2).div (hasDerivAt_id' x) h.1.ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [(hd x h).deriv,mul_one]
  exact div_pos (sub_pos.mpr ((div_lt_iff₀ h.1).mp (logRatio_upper h.1 h.2))) (sq_pos_of_pos h.1)

end Patterns.Weighted.Eventual
