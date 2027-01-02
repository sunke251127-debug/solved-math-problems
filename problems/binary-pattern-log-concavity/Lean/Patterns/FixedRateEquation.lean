import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Patterns.FixedRateOptimizer

/-!
# The critical point equation for the sharp constant

Match the polynomial condition with 2u S′(u)=(P−2) S(u).
There is a single solution in the open unit interval and
it gives the unique maximum on the closed interval.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Finset

variable {P : ℕ} {u : ℝ}

theorem geometric_deriv (P : ℕ) (u : ℝ) :
    HasDerivAt (geometric P) (∑ i ∈ range P, (i:ℝ)*u^(i-1)) u := by
  exact HasDerivAt.fun_sum (A:=fun i : ℕ => fun y : ℝ => y^i)
    (fun i _ => hasDerivAt_pow i u)

theorem moment_deriv (hp : 2 ≤ P) (u : ℝ) :
    moment P (P-2) u = 2*u*deriv (geometric P) u-((P:ℝ)-2)*geometric P u := by
  rw [(geometric_deriv P u).deriv,moment,geometric,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sub hp,Nat.cast_ofNat]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring

theorem equation (hp : 3 ≤ P) :
    ∃! u : ℝ, u ∈ Set.Ioo (0:ℝ) 1 ∧
      2*u*deriv (geometric P) u=((P:ℝ)-2)*geometric P u := by
  have h : 2 ≤ P := by omega
  obtain ⟨u,hu,hz⟩ := moment_root hp
  refine ⟨u,⟨hu,sub_eq_zero.mp ((moment_deriv h u).symm.trans hz)⟩,?_⟩
  rintro v ⟨hv,he⟩
  exact moment_unique hp hv.1 hu.1 ((moment_deriv h v).trans (sub_eq_zero.mpr he)) hz

theorem evaluate_root (hp : 3 ≤ P) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (he : 2*u*deriv (geometric P) u=((P:ℝ)-2)*geometric P u) :
    cap P = objective P u ∧
      ∀ v : ℝ, 0 ≤ v → v ≠ u → objective P v < objective P u := by
  have hh := (moment_deriv (by omega : 2 ≤ P) u).trans (sub_eq_zero.mpr he)
  exact ⟨optimizer hp hu.1 hu.2 hh,fun _ hv hn => moment_max hp hu.1 hh hv hn⟩

theorem two_objective (u : ℝ) : objective 2 u = 4/(1+u)^2 := by
  simp [objective,geometric,sum_range_succ]

theorem closed_max (hp : 2 ≤ P) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, cap P = objective P u ∧
      ∀ v : ℝ, 0 ≤ v → v ≠ u → objective P v < objective P u := by
  rcases eq_or_lt_of_le hp with h|h
  · subst P
    refine ⟨0,⟨le_rfl,zero_le_one⟩,by rw [cap_two,two_objective]; norm_num,?_⟩
    intro v hv he
    rw [two_objective,two_objective,add_zero,one_pow]
    have ht := hv.lt_of_ne he.symm
    exact div_lt_div_of_pos_left (by norm_num) zero_lt_one
      (by nlinarith only [ht,sq_nonneg v])
  obtain ⟨u,hu,hz⟩ := moment_root (by omega : 3 ≤ P)
  exact ⟨u,⟨hu.1.le,hu.2.le⟩,optimizer (by omega) hu.1 hu.2 hz,
    fun _ hv he => moment_max (by omega) hu.1 hz hv he⟩

end Patterns.Weighted.FixedRate
