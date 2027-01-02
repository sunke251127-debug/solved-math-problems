import Patterns.AxisFlowEllipseImaginary

/-!
# Averaging a pointwise estimate over two independent steps

The sums of products separate. The quadratic
difference has mean twice the centered variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

theorem ellipse_average (p : ℕ) (f h c s : ℕ → ℝ) (q : ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hh : ∀ i j, i < p → j < p →
      q^2*(h i-h j)^2/2 ≤ 1-(c i*c j+s i*s j)) :
    q^2*((∑ i ∈ range p, h i^2*f i)*(∑ i ∈ range p, f i) -
      (∑ i ∈ range p, h i*f i)^2) ≤
      (∑ i ∈ range p, f i)^2 - ((∑ i ∈ range p, f i*c i)^2+
        (∑ i ∈ range p, f i*s i)^2) := by
  have he : (∑ i ∈ range p, ∑ j ∈ range p,
      q^2/2*((h i^2*f i)*f j+f i*(h j^2*f j)-2*((h i*f i)*(h j*f j)))) ≤
      ∑ i ∈ range p, ∑ j ∈ range p,
        (f i*f j-((f i*c i)*(f j*c j)+(f i*s i)*(f j*s j))) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    linarith only [mul_le_mul_of_nonneg_right (hh i j (mem_range.mp hi) (mem_range.mp hj))
      (mul_nonneg (hf i) (hf j))]
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,← sum_mul] at he
  linarith only [he]

theorem ellipse_angle_diff (p : ℕ) (i j : ℕ) (x t : ℝ) :
    ellipseAngle p t j-ellipseAngle p t i =
      (phaseLength p x i-phaseLength p x j)*t := by
  unfold ellipseAngle phaseLength
  ring

theorem ellipse_pair (hp : 0 < p) (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) (x : ℝ)
    (hi : i < p) (hj : j < p) :
    ellipseChord p t^2*(phaseLength p x i-phaseLength p x j)^2/2 ≤
      1-(Real.cos (ellipseAngle p t i)*Real.cos (ellipseAngle p t j)+
        Real.sin (ellipseAngle p t i)*Real.sin (ellipseAngle p t j)) := by
  have hd : |phaseLength p x i-phaseLength p x j| ≤ (p:ℝ) := by
    have he : (i:ℝ) ≤ p := by exact_mod_cast hi.le
    have hf : (j:ℝ) ≤ p := by exact_mod_cast hj.le
    unfold phaseLength
    rw [abs_le]
    constructor <;> linarith only [he,hf,Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have hh := ellipse_cosine hp ht hl hd
  rw [← ellipse_angle_diff,Real.cos_sub] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
