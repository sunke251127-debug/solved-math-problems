import Patterns.ParityStationary
import Mathlib.Topology.Order.IntermediateValue

/-! After rescaling the contrast, the square-normalized maximum falls
with the degree. The comparison uses two finite difference identities. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

private theorem tangent_aux {z : ℝ} (hz : 0 ≤ z) (l : ℕ) :
    0 ≤ 1-((l:ℝ)+1)*z^l+l*z^(l+1) := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    push_cast
    rw [pow_succ z (l+1),pow_succ z l]
    rw [pow_succ z l] at ih
    have hh : 0 ≤ ((l:ℝ)+1)*z^l*(1-z)^2 := by positivity
    linarith only [ih,hh]

private theorem skew_aux {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (D : ℕ) :
    ((D:ℝ)+2)*z*(1-z^D) ≤ D*(1-z^(D+2)) := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    have hh := mul_nonneg (sub_nonneg.mpr hu) (tangent_aux hz (D+1))
    push_cast at hh ⊢
    simp only [pow_succ] at ih hh ⊢
    linarith only [ih,hh]

private theorem compare {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (d : ℕ) :
    ((d:ℝ)+4)^2*boost (d+2) (x^(d+2)) ≤ ((d:ℝ)+2)^2*boost d (x^(d+4)) := by
  have hh := skew_aux (sq_nonneg x) (pow_le_one₀ hx hu) (d+2)
  push_cast at hh
  rw [show (d:ℝ)+2+2=d+4 by ring,← pow_mul,← pow_mul,mul_comm 2 (d+2),
    show (d+2+2:ℕ)=d+4 by omega,mul_comm 2 (d+4),pow_mul,pow_mul] at hh
  have he := pow_le_pow_left₀ (mul_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_one₀ (pow_nonneg hx _) (pow_le_one₀ hx hu)))) hh 2
  have hc (q : ℝ) (j : ℕ) : boost j q=q^j*(1-q^2)^2/(1+q^(j+2))^2 := by
    rw [pow_add,boost,extra]
  rw [hc,hc,← pow_mul x (d+2) (d+2),← pow_mul x (d+2) (d+2+2),
    ← pow_mul x (d+4) d,← pow_mul x (d+4) (d+2),
    show (d+2)*(d+2)=(d+4)*d+4 by ring,
    show (d+2)*(d+2+2)=(d+4)*(d+2) by ring,pow_add x ((d+4)*d) 4,
    ← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hx ((d+4)*d))]

theorem penalty_decreases (d : ℕ) :
    ((d:ℝ)+4)^2*penalty (d+2) ≤ ((d:ℝ)+2)^2*penalty d := by
  have hc : Continuous (fun x : ℝ => x^(d+2)) := continuous_id.pow _
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ)≤1) hc.continuousOn
    (show peak (d+2) ∈ Set.Icc ((0:ℝ)^(d+2)) ((1:ℝ)^(d+2)) by
      rw [zero_pow (by omega),one_pow]
      exact ⟨peak_nn _,(peak_lt _).le⟩)
  have hh := compare hx.1 hx.2 d
  dsimp only at he
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (boost_le _ (pow_nonneg hx.1 _) (pow_le_one₀ hx.1 hx.2)) (sq_nonneg _))

end Patterns.Parity
