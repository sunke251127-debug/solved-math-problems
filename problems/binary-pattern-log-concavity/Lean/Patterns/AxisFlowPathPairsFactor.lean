import Patterns.AxisFlowPathPairsSum

/-!
# Removing a specified linear factor

Normalize the quotient at zero and retain every other root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum Real

variable {n m a b i j k d r : ℕ} {u v x y : ℝ} {P Q : ℝ[X]}

namespace PathPairs

theorem factor_out (hx : 0 < x) (hp : eval 0 P=1)
    (hd : P.natDegree ≤ m+1) (hz : eval (-(1/x)) P=0) :
    ∃ Q : ℝ[X], P=PathSpectrum.factor x*Q ∧ eval 0 Q=1 ∧ Q.natDegree ≤ m := by
  obtain ⟨R,hr⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (-(1/x)) from hz)
  let Q := C (1/x)*R
  have he : P=PathSpectrum.factor x*Q := by
    have ha : C x*C (1/x)=(1:ℝ[X]) := by
      rw [← map_mul,mul_one_div_cancel hx.ne',map_one]
    rw [hr,PathSpectrum.factor]
    unfold Q
    rw [← mul_assoc,add_mul,mul_right_comm (C _) X,ha,one_mul,one_mul,map_neg,sub_neg_eq_add]
  have hc : eval 0 Q=1 := by simpa [he,PathSpectrum.factor] using hp
  have hq : Q ≠ 0 := by intro h; simp [h] at hc
  have hf : (PathSpectrum.factor x).natDegree=1 := by
    simpa [PathSpectrum.factor] using natDegree_linear (b:=1) hx.ne'
  have ht : PathSpectrum.factor x ≠ 0 := by intro he'; simp [he'] at hf
  rw [he,natDegree_mul ht hq,hf] at hd
  exact ⟨Q,he,hc,by omega⟩

theorem keep_root (hy : 0 < y) (hne : x ≠ y)
    (he : P=PathSpectrum.factor x*Q) (h : eval (-(1/y)) P=0) :
    eval (-(1/y)) Q=0 := by
  rw [he,eval_mul] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  simp only [PathSpectrum.factor,eval_add,eval_mul,eval_C,eval_X,eval_one]
  intro hx
  field_simp at hx
  exact hne (by linarith only [hx])

end PathPairs

end Patterns.Weighted.AxisFlow
