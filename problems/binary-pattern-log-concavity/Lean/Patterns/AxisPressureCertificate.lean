import Patterns.AxisPressureQuadratic

/-!
# A rational certificate for an unbounded weight range

Each certificate has a lower length B, a lower rescaled
weight u and a strict upper target r. Its four numerical
conditions are independent of the actual length and weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Set

variable {p B : ℕ} {c u r z : ℝ}

def Certificate (B : ℕ) (u c r : ℝ) : Prop :=
  55 ≤ B ∧ 8 ≤ c ∧ c ≤ 54 ∧ 0 < u ∧ 7800 ≤ u*c^2 ∧
    15 ≤ 196*u*c^2 * radius B c ^ (B-2) ∧
    0 ≤ r ∧ r ≤ 1 ∧ upperSquare (1/c) < r * lowerVar (1/c) (1/B)

theorem Certificate.profile_bound (h : Certificate B u c r)
    (hp : B ≤ p) (hz : u*(p:ℝ)^2 ≤ z) :
    ∃ x ∈ Ioo (0:ℝ) 1, Density.profile p x z < r := by
  obtain ⟨hB,hc,hc',hu,hl,hr,hr₀,hr₁,he⟩ := h
  have hp' : 0 < p := by omega
  have hB' : 0 < B := by omega
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  have h₀ : 0 < c := by linarith
  have h₁ := hB.trans hp
  obtain ⟨x,hx,ht,he'⟩ := radius_root hB hp hc hc' hu hr hz
  have h := ht.trans_lt (radius_mem h₁ hc hc').2
  refine ⟨x,⟨hx,h⟩,?_⟩
  rw [Density.profile,exact_share h₁ hz' hx h he',
    div_lt_iff₀ (spread_pos hp' hx h (by norm_num) (by norm_num)),
    scale_mean hp',scale_spread hp',mul_pow,mul_left_comm r]
  have hd : (1:ℝ)/p ≤ 1/B :=
    div_le_div_of_nonneg_left one_pos.le (by positivity) (by exact_mod_cast hp)
  have hA : 1/c ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact mul_lt_mul_of_pos_left (box_test (width_pos hp' hx h).le
    (radius_width h₁ hc hc' ht) hA (by positivity) hd
    (geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le h hp'.ne')).le
    (radius_cutoff h₁ hc hc' hu hl hz hx ht he') hr₀ hr₁ he) (by positivity)

end Patterns.Weighted.AxisPressure
