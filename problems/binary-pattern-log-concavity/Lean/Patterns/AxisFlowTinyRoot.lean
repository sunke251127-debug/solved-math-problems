import Patterns.AxisFlowTinyLinear

/-!
# Quadratic approximation of the leading root

Multiply the error by the gap at angle zero. The extra
term is exactly the product of the two displacements.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_remove (hv : 0 ≤ v) (hq : 0 ≤ q) (ha : ‖A-1‖ ≤ 2*v/3)
    (hb : ‖B+(q:ℂ)‖ ≤ 1/1000000)
    (hh : ‖A+B+ -(A*B)-1+↑((1+q)*v/2:ℝ)‖ ≤ t/2*((1+q)*v)) :
    ‖A-1+↑(v/2:ℝ)‖ ≤ (t/2+1/1000000)*v := by
  have he : (↑(1+q:ℝ):ℂ)*(A-1+↑(v/2:ℝ)) =
      A+B+ -(A*B)-1+↑((1+q)*v/2:ℝ)+(A-1)*(B+(q:ℂ)) := by
    push_cast
    ring
  have hg : 0 < 1+q := by positivity
  apply le_of_mul_le_mul_left _ hg
  have hn : (1+q)*‖A-1+↑(v/2:ℝ)‖ =
      ‖(↑(1+q:ℝ):ℂ)*(A-1+↑(v/2:ℝ))‖ := by rw [norm_mul,Complex.norm_of_nonneg hg.le]
  rw [hn,he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith only [hh,mul_le_mul ha hb (norm_nonneg _) (by positivity),hv,mul_nonneg hq hv]

theorem CompactScan.tiny_root (h : CompactScan c z x) (hu : x ≤ 1/1000000000)
    (ht : 0 ≤ t) (hl : t ≤ 1) (h₁ : t^2*Density.spread c.p x (Density.share c.p x z) ≤ 1/10^14)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    let v := t^2*Density.spread c.p x (Density.share c.p x z)
    ‖A-1+↑(v/2:ℝ)‖ ≤ (t/2+1/1000000)*v := by
  obtain ⟨hx,hy⟩ := h.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hy h.data.weight
  have hq := (wave_ratio_range he hf).1
  have ha := (hh.distance hp hx hy he hf (by linarith only [h₁,hq])).1
  have hb := hh.tiny_other hp hx hy he hf h₁
  have hm := h.tiny_average hu ht hl
  dsimp only at hm
  rw [hh.lin,hh.const] at hm
  exact tiny_remove (mul_nonneg (sq_nonneg t) (Density.spread_pos hp hx hy he hf).le)
    hq.le ha hb hm

end Patterns.Weighted.AxisFlow
