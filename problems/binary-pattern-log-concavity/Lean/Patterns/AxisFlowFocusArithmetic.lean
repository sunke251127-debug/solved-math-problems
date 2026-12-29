import Patterns.AxisFlowOuterCenter

/-!
# A one-sided test on the count coordinates

The product of the neighbors is bounded above by
the square of their arithmetic mean. The exact
factor in the flat reference absorbs the quadratic
correction, even at the smallest positive score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem focus_mean (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ R)
    (hl : R ≤ L) (hq : 0 ≤ q) (hb : q ≤ 1)
    (hm : (L+1)*(1-u*v) ≤ q) :
    2*R*(1-(u+v)/2) ≤ q := by
  let y := (u+v)/2
  have hy : 0 ≤ y := by unfold y; positivity
  rcases le_total 1 y with ht|ht
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*R)
      (sub_nonpos.mpr ht)).trans hq
  have hs : u*v ≤ y^2 := by
    unfold y
    linarith only [sq_nonneg (u-v)]
  have he : (L+1)*(1-y^2) ≤ q :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1)
      (by linarith only [hr,hl] : 0 ≤ L+1)).trans hm
  have hn : (L+1)*(1-y) ≤ 1 := by
    have hh : y^2 ≤ y := by rw [sq]; exact mul_le_of_le_one_left hy ht
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1)
      (by linarith only [hr,hl] : 0 ≤ L+1)).trans (he.trans hb)
  have hd : 0 ≤ (L+1)*(1+y)-2*R := by linarith only [hn,hl]
  change 2*R*(1-y) ≤ q
  linarith only [he,mul_nonneg hd (sub_nonneg.mpr ht)]

theorem ArcPanel.focus (A : ArcPanel) (hz : 0 ≤ z) (hi : 0 < c.row z c.k)
    (hq : 0 ≤ q) (hb : q ≤ 1) (hg : c.gap z ≤ q*Patterns.Weighted.scale 1 c.k) :
    2*(A.basic c z (saddleScale c)).curv ≤ q := by
  have hp (i : ℕ) : 0 ≤ A.val c z i :=
    mul_nonneg (div_nonneg (pow_nonneg A.scale_pos.le _) (pow_nonneg A.scale_pos.le _))
      (div_nonneg (c.row_nonneg _ hz) hi.le)
  have hn : 0 < (c.k:ℝ)+1 := by positivity
  have hs : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
    obtain ⟨_,ht,hu⟩ := slot_range c
    exact_mod_cast (by omega : slotsAt c ≤ c.k+1)
  rw [A.basic_eq c hz]
  simp only [arcTriple,A.center hi,saddle_scale_sq]
  rw [← mul_assoc]
  apply focus_mean (hp _) (hp _) (slots_pos c).le hs hq hb
  rw [A.product]
  rw [Center.gap,Patterns.Weighted.scale,← mul_div_assoc,le_div_iff₀ (by positivity)] at hg
  apply le_of_mul_le_mul_left _ hn
  linarith only [hg]

end Patterns.Weighted.AxisFlow
