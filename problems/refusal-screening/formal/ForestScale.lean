import ForestPair

/-! Support-size and incidence tests for recognizing equality without a flow. -/
namespace Screening.Forest

theorem parameters {t C d b : ℝ} (ht : 6 ≤ t) (hc : 6*t ≤ C)
    (lo : 0 ≤ d) (hi : d ≤ t) (p : C-d-1 ≤ 2*b) (q : 2*b ≤ C-d+1) :
    C/3 ≤ b ∧ C/3 ≤ C-1-b ∧ b+d ≤ 2*C/3 ∧ 7*C/6 < C^2/9 := by
  have h : 36 ≤ C := by linarith only [ht,hc]
  have a := mul_le_mul_of_nonneg_right h (show 0 ≤ C by linarith only [h])
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ht,hc,lo,hi,p,q,h,a]

theorem external_marks {C b : ℝ} (hc : 0 ≤ C) (hp : C/3 ≤ b)
    (hq : C/3 ≤ C-1-b) : C^2/9 ≤ b*(C-1-b) := by
  have e : 0 ≤ C/3 := by linarith only [hc]
  linarith only [mul_le_mul hp hq e (e.trans hp)]

theorem optional_count {C b d h : ℝ} (u : 0 ≤ b+d)
    (v : b+d ≤ 2*C/3) : h*(b-h+d) ≤ C^2/9 := by
  linarith only [mul_self_le_mul_self u v,sq_nonneg (2*h-b-d)]

theorem mark_rounding {C t b c p q : ℝ} (ht : 6 ≤ t) (e : p+q=t)
    (bp : 2*b ≤ C-p+1) (cq : 2*c ≤ C-q+1) : 1 ≤ C-1-b-c := by
  linarith only [ht,e,bp,cq]

theorem forced_degrees {t M P D : ℝ} (ht : 6 < t) (deg : D ≤ t*M)
    (v : -M+D/4+(P-M)/2 ≥ (t-4)*P/4) (u : M ≤ P) :
    M=P := by
  have b : t*(P-M) ≤ 6*(P-M) := by linarith only [v,deg]
  by_contra n
  exact (mul_lt_mul_of_pos_right ht (sub_pos.mpr (lt_of_le_of_ne u n))).not_ge b

theorem tree_not_optimal {t : ℝ} (h : 6 ≤ t) :
    t < 2*(t-4)*(t-2) := by
  linarith only [h,sq_nonneg (t-6)]

end Screening.Forest
