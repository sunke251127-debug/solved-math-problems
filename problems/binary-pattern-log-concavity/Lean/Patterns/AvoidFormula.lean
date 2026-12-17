import Patterns.AvoidOptimal

/-! Evaluation of the cutoff including the first-column
boundary term and both choices of scale. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

variable (w : Family)

theorem avoid_after_first (hz : w.z=0) (k : ℕ) (hk : 2 ≤ k) :
    gamma w.model k = 1 := by
  have ht : w.model.z=0 := hz
  simp [gamma,det,ht,zero_pow (by omega : k+w.model.rowShift-1 ≠ 0)]

theorem avoid_gamma (hz : w.z=0) (k : ℕ) : 1 ≤ gamma w.model k := by
  have ht : w.model.z=0 := hz
  have he := w.model.hb
  have hp := w.model.hp
  simp only [gamma,det,ht,neg_zero,sub_zero,le_add_iff_nonneg_right]
  positivity

theorem avoid_best (hz : w.z=0) (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    w.best useDegree K = scale (w.correction useDegree) K := by
  unfold best cutoff column
  rw [w.avoid_after_first hz (K+1) (by omega),mul_one]
  by_cases hx : w.correction useDegree=0
  · have he (i : ℕ) : scale 0 i = 1 := by
      rw [scale,add_zero,div_self (by positivity)]
    rw [hx,he,he,one_mul,min_eq_right (w.avoid_gamma hz K)]
  · have hh : w.model.boundary = 0 := by
      simp only [model,correction] at hx ⊢
      cases useDegree <;> cases hb : w.base <;> cases ht : w.start <;> simp_all
    have hu : 0 ≤ w.correction useDegree := by unfold correction; split <;> positivity
    have ht : w.model.z=0 := hz
    have hv : gamma w.model K = 1 := by simp [gamma,det,ht,hh]
    rw [hv,mul_one,min_eq_left]
    unfold scale
    push_cast
    field_simp
    linarith only [hu]

theorem avoid_sInf_formula (hz : w.z=0) (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧
      x = w.gap useDegree n k} = scale (w.correction useDegree) K :=
  (w.avoid_sInf hz useDegree K hK).trans (w.avoid_best hz useDegree K hK)

theorem avoid_degree (hz : w.z=0) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hu : 0 < w.words n k) : 1 < w.gap true n k := by
  have he := w.avoid_cutoff_bound hz true k hk n k hn le_rfl hu
  rw [w.avoid_best hz true k hk,scale,correction,if_pos rfl,add_zero,
    div_self (by positivity)] at he
  exact he

end Patterns.Weighted.Family
