import Patterns.AxisFlowBroadTaylor

/-!
# Real part of a difference of powers

For a real comparison base the linear term depends
only on the real part of the one-step discrepancy.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_project (hx : 0 ≤ x) (ha : ‖A‖ ≤ x) (hb : ‖(a:ℂ)‖ ≤ x)
    (hv : ‖A-(a:ℂ)‖ ≤ v) (hw : |(A-(a:ℂ)).re| ≤ w) (n : ℕ) :
    |(A^(n+2)-(a:ℂ)^(n+2)).re| ≤
      ((n:ℝ)+2)*w*x^(n+1)+((n:ℝ)+2)*((n:ℝ)+1)/2*v^2*x^n := by
  have hl : |(((n:ℂ)+2)*(A-(a:ℂ))*(a:ℂ)^(n+1)).re| ≤ ((n:ℝ)+2)*w*x^(n+1) := by
    have he : (n:ℂ)+2=↑((n:ℝ)+2) := by push_cast <;> rfl
    have hm := pow_le_pow_left₀ (norm_nonneg _) hb (n+1)
    rw [Complex.norm_real,Real.norm_eq_abs,← abs_pow] at hm
    rw [he,← Complex.ofReal_pow,broad_mul_re,Complex.re_ofReal_mul,abs_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) hm (abs_nonneg _)
      (mul_nonneg (by positivity) ((abs_nonneg _).trans hw))
  have hh := (Complex.abs_re_le_norm _).trans (broad_taylor hx ha hb hv n)
  rw [broadRemainder,Complex.sub_re] at hh
  have ht (y z : ℝ) : |y| ≤ |z|+|y-z| := by
    have hh := abs_add_le z (y-z)
    rwa [show z+(y-z)=y by ring] at hh
  exact (ht _ _).trans (add_le_add hl hh)

theorem broad_powers (hr : 2 ≤ r) (hx : 0 ≤ x) (ha : ‖A‖ ≤ x) (hb : ‖(a:ℂ)‖ ≤ x)
    (hv : ‖A-(a:ℂ)‖ ≤ v) (hw : |(A-(a:ℂ)).re| ≤ w)
    (h₁ : x^(r-1) ≤ g) (h₂ : x^(r-2) ≤ g) :
    ‖A^r-(a:ℂ)^r‖ ≤ (r:ℝ)*v*g ∧
    |(A^r-(a:ℂ)^r).re| ≤ ((r:ℝ)*w+(r:ℝ)^2*v^2/2)*g := by
  have hn := (norm_nonneg _).trans hv
  have hm := (abs_nonneg _).trans hw
  have ht := bell_telescope hx ha hb hv (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),← Nat.cast_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ r)] at ht
  refine ⟨ht.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)),?_⟩
  have hp := broad_project hx ha hb hv hw (r-2)
  rw [Nat.sub_add_cancel hr,show r-2+1=r-1 by omega,Nat.cast_sub hr,Nat.cast_ofNat] at hp
  have hg : 0 ≤ g := (pow_nonneg hx _).trans h₂
  have h₃ : 0 ≤ (r:ℝ)-2+1 := by
    have hl : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hl]
  have h₄ : 0 ≤ (r:ℝ)-2+2 := by linarith only [h₃]
  linarith only [hp,mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₄ hm),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ((r:ℝ)-2+2)*((r:ℝ)-2+1)/2*v^2 by positivity),
    show 0 ≤ (r:ℝ)*v^2*g by positivity]

end Patterns.Weighted.AxisFlow
