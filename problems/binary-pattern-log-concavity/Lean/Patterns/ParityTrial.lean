import Patterns.ParityStationary
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The limiting equation is y tanh (y/2) = 2. Exponential trials
make the degree-dependent power exactly exp (−y). -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

def residual (y : ℝ) := y*(1-Real.exp (-y))-2*(1+Real.exp (-y))

theorem residual_strict : StrictMonoOn residual (Set.Ici 0) := by
  intro x hx y _ h
  have hl : 0 ≤ x := hx
  have he := Real.exp_lt_exp.mpr (neg_lt_neg h)
  have hp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)
  have hm : x*(1-Real.exp (-x)) ≤ y*(1-Real.exp (-y)) :=
    mul_le_mul h.le (by linarith) (by linarith) (hl.trans h.le)
  unfold residual
  linarith only [he,hm]

private theorem residual_low : residual 2<0 := by
  unfold residual
  linarith only [Real.exp_pos (-2)]

private theorem residual_high : 0<residual 4 := by
  have hh : Real.exp (-4) ≤ 1/5 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 4])
  unfold residual
  linarith only [hh]

private theorem root_exists : ∃ y ∈ Set.Icc (2:ℝ) 4, residual y=0 := by
  have he : Continuous (fun x : ℝ => Real.exp (-x)) := Real.continuous_exp.comp continuous_id.neg
  have hc : Continuous residual :=
    (continuous_id.mul (continuous_const.sub he)).sub
      (continuous_const.mul (continuous_const.add he))
  exact intermediate_value_Icc (by norm_num : (2:ℝ)≤4) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (residual 2) (residual 4) from ⟨residual_low.le,residual_high.le⟩)

def root : ℝ := Classical.choose root_exists

theorem residual_root : residual root=0 := (Classical.choose_spec root_exists).2

theorem root_range : 2 < root ∧ root < 4 := by
  have he : root ∈ Set.Icc (2:ℝ) 4 := (Classical.choose_spec root_exists).1
  exact ⟨lt_of_le_of_ne he.1 (by intro h; have hh := residual_low; rw [h,residual_root] at hh; exact hh.false),
    lt_of_le_of_ne he.2 (by intro h; have hh := residual_high; rw [← h,residual_root] at hh; exact hh.false)⟩

theorem root_iff {x : ℝ} (hx : 0 ≤ x) : residual x=0 ↔ x=root :=
  ⟨fun he => residual_strict.injOn hx (show 0 ≤ root by linarith [root_range.1])
    (he.trans residual_root.symm),by rintro rfl; exact residual_root⟩

def trial (y : ℝ) (d : ℕ) := Real.exp (-y/((d:ℝ)+2))

theorem trial_pow (d : ℕ) (y : ℝ) : trial y d^(d+2)=Real.exp (-y) := by
  rw [trial,← Real.exp_nat_mul]
  push_cast
  congr 1
  field_simp

theorem degree_top : Tendsto (fun d : ℕ => (d:ℝ)+2) atTop atTop :=
  tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop

theorem trial_limit (y : ℝ) : Tendsto (trial y) atTop (𝓝 1) := by
  have hh := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := -y)).div_atTop degree_top)
  rw [Real.exp_zero] at hh
  exact hh

theorem trial_scaled (y : ℝ) :
    Tendsto (fun d : ℕ => ((d:ℝ)+2)*(1-trial y d)) atTop (𝓝 y) := by
  have hh := (trial_limit y).const_mul y
  rw [mul_one] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
  · intro d
    have he := Real.add_one_le_exp (-(-y/((d:ℝ)+2)))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
    field_simp at he
    simp only [trial,neg_div]
    linarith only [he]
  · intro d
    have he := Real.add_one_le_exp (-y/((d:ℝ)+2))
    field_simp at he
    simp only [trial,neg_div]
    linarith only [he]

theorem trial_equation (y : ℝ) :
    Tendsto (fun d => equation d (trial y d)) atTop (𝓝 (2*residual y)) := by
  have h₁ := ((trial_scaled y).mul ((trial_limit y).const_add 1)).mul_const (1-Real.exp (-y))
  have h₂ := ((((trial_limit y).pow 2).const_add 1).const_mul 2).mul_const (1+Real.exp (-y))
  have hh := h₁.sub h₂
  rw [show y*(1+1)*(1-Real.exp (-y))-2*(1+1^2)*(1+Real.exp (-y)) = 2*residual y by
    unfold residual; ring] at hh
  apply hh.congr'
  filter_upwards with d
  rw [equation,trial_pow]
  ring

end Patterns.Parity
