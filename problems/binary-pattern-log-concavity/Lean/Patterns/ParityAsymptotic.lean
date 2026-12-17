import Patterns.ParityTrial

/-! Asymptotic optimal length ratio and exact leading term of
the maximum correction. No differentiation of a moving maximum. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

private theorem trial_mem {y : ℝ} (hy : 0 ≤ y) (d : ℕ) : trial y d ∈ Set.Icc 0 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))⟩

theorem peak_scaled :
    Tendsto (fun d : ℕ => ((d:ℝ)+2)*(1-peak d)) atTop (𝓝 root) := by
  have hr : 0 ≤ root := by linarith [root_range.1]
  have hp (d : ℕ) : peak d ∈ Set.Icc 0 1 := ⟨peak_nn d,(peak_lt d).le⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,h₁,h₂⟩ := exists_between (max_lt ha (by linarith [root_range.1] : 0 < root))
    obtain ⟨hay,hy⟩ := max_lt_iff.mp h₁
    have he : 2*residual y<0 := by
      have hh := residual_strict hy.le hr h₂
      linarith only [hh,residual_root]
    filter_upwards [(trial_scaled y).eventually_const_lt hay,(trial_equation y).eventually_lt_const he]
      with d hd ht
    have hh : peak d < trial y d := by
      by_contra! h
      have hq := (equation_strict d).antitoneOn (trial_mem hy.le d) (hp d) h
      linarith only [ht,hq,equation_peak d]
    exact hd.trans (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  · intro b hb
    obtain ⟨y,hy,hyb⟩ := exists_between hb
    have hy₀ := hr.trans hy.le
    have he : 0<2*residual y := by
      have hh := residual_strict hr hy₀ hy
      linarith only [hh,residual_root]
    filter_upwards [(trial_scaled y).eventually_lt_const hyb,(trial_equation y).eventually_const_lt he]
      with d hd ht
    have hh : trial y d < peak d := by
      by_contra! h
      have hq := (equation_strict d).antitoneOn (hp d) (trial_mem hy₀ d) h
      linarith only [ht,hq,equation_peak d]
    exact lt_trans (mul_lt_mul_of_pos_left (by linarith) (by positivity)) hd

theorem peak_limit : Tendsto peak atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (peak_scaled.div_atTop degree_top)
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards with d
  rw [mul_div_cancel_left₀ _ (by positivity),sub_sub_cancel]

theorem short_ratio_limit :
    Tendsto (fun d : ℕ => ((d:ℝ)+2)*fraction (peak d)) atTop (𝓝 (root/2)) := by
  have hh := peak_scaled.div (peak_limit.const_add 1) (by norm_num)
  rw [show (1:ℝ)+1=2 by norm_num] at hh
  apply hh.congr'
  filter_upwards with d
  rw [Pi.div_apply,fraction,mul_div_assoc]

private theorem critical_penalty {q D P : ℝ} (hp : 0 < q) (ht : 0 ≤ P)
    (he : D*(1-q^2)*(1-P)=2*(1+q^2)*(1+P)) :
    D^2*(P/q^2*(1-q^2)^2/(1+P)^2)=
      ((D*(1-q)*(1+q))^2-4*(1+q^2)^2)/(4*q^2) := by
  have hh := congrArg (fun z : ℝ => z^2) he
  dsimp only at hh
  field_simp
  linarith only [hh]

theorem penalty_identity {d : ℕ} (hd : 0 < d) :
    let q := peak d
    let D := (d:ℝ)+2
    D^2*penalty d=((D*(1-q)*(1+q))^2-4*(1+q^2)^2)/(4*q^2) := by
  have he := equation_peak d
  unfold equation at he
  have hh := critical_penalty (peak_pos hd) (pow_nonneg (peak_nn d) (d+2))
    (sub_eq_zero.mp he)
  rw [pow_add,mul_div_cancel_right₀ _ (pow_pos (peak_pos hd) 2).ne'] at hh
  exact hh

theorem penalty_scaled :
    Tendsto (fun d : ℕ => ((d:ℝ)+2)^2*penalty d) atTop (𝓝 (root^2-4)) := by
  have ha := (peak_scaled.mul (peak_limit.const_add 1)).pow 2
  have hb := (((peak_limit.pow 2).const_add 1).pow 2).const_mul 4
  have hh := (ha.sub hb).div ((peak_limit.pow 2).const_mul 4) (by norm_num)
  rw [show ((root*(1+1))^2-4*(1+1^2)^2)/(4*1^2)=root^2-4 by ring] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd using (penalty_identity hd).symm

end Patterns.Parity
