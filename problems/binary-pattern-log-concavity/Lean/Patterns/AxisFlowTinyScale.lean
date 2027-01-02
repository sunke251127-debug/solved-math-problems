import Patterns.AxisFlowTinyLarge

/-!
# Controlling the two displacements by one number

Widths one and three have displacement at most one half
before centering. Width two has a smaller displacement
still. In the other cases use the extra power of x.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_floor (hp : 0 < p) (hx : 0 < x) (hh : x < 1) (he : 0 < e) (hf : e < 1) :
    0 ≤ angleExtra p x e ∧ phaseVar x+angleExtra p x e ≤ Density.spread p x e := by
  constructor
  · exact mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr (pow_le_one₀ he.le hf.le))) (sq_nonneg _)
  rw [saddle_spread,fixedSpread,phaseVar,angleExtra]
  linarith only [mul_nonneg he.le (Density.variance_nonneg hp hx hh)]

theorem tiny_scale (hp : 0 < p) (hw : p ≤ 54) (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 0 < z) (ht : z ≤ 1187800) :
    ∃ l : ℝ, 2*|saddleLoss p x| ≤ l ∧
      l*angleExtra p x (Density.share p x z) ≤ angleExtra p x (Density.share p x z)+phaseVar x/5 := by
  have hh : x < 1 := by linarith only [hu]
  have hg := outer_var_pos hx hh
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh hz
  obtain ⟨ha,hb⟩ := tiny_mean hp hx hu
  by_cases hl : 4 ≤ p
  · have hc : (4:ℝ) ≤ p := by exact_mod_cast hl
    refine ⟨p,?_,?_⟩
    · suffices |saddleLoss p x| ≤ (p:ℝ)/2 by linarith only [this]
      rw [abs_le]
      unfold saddleLoss Density.cost
      constructor <;> linarith only [hc,hb,hu,ha]
    exact (tiny_large hl hw hx hu hz ht).trans
      (le_add_of_nonneg_left (tiny_floor hp hx hh he hf).1)
  refine ⟨1,?_,by linarith only [hg]⟩
  by_cases ho : p=2
  · have hd : saddleLoss p x = -Density.mean p x := by
      rw [ho]
      norm_num [saddleLoss,Density.cost]
    rw [hd,abs_neg,abs_of_nonneg ha]
    linarith only [hb,hu]
  have hd := angle_odd_loss (by omega : p=1 ∨ p=3) hx (by linarith only [hu])
  nlinarith only [hd,sq_abs (saddleLoss p x),abs_nonneg (saddleLoss p x)]

end Patterns.Weighted.AxisFlow
