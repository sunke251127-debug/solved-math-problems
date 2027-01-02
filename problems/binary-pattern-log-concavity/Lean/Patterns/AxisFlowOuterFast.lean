import Patterns.AxisFlowOuterBlocks
import Patterns.AxisFlowOuterCosine

/-!
# Free geometric decay for all sufficiently large scores

The number of paired blocks grows with the score.
All comparisons of powers at the cutoff use exact
rational constants.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem outer_five_million (hk : 5000000 ≤ k) (hq : 0 < q)
    (hh : q^2 ≤ 512*((k:ℝ)+3)) (hy : 0 ≤ y) (hu : y ≤ 1)
    (ht : y^2*(1+(39/10)/q) ≤ 1) : OuterSmall k y := by
  let n := (k-3)/400
  have hw : 5000000 ≤ (k:ℝ)+3 := by exact_mod_cast (by omega : 5000000 ≤ k+3)
  have hn : (k:ℝ)+3 ≤ 402*(n:ℝ) := by
    exact_mod_cast (show k+3 ≤ 402*n by unfold n; omega)
  have hm : 2*n*200 ≤ k-3 := by unfold n; omega
  exact outer_block hy hu (by positivity) ht hm
    (outer_magnitude_power hw (by positivity) (outer_magnitude hw hq hh hn))

theorem SaddlePoint.outer_small (h : SaddlePoint c z x) (hr : h.range)
    (hk : 5000000 ≤ c.k) : OuterSmall c.k (waveCut x (outerAngle c.p)) := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨ha,hb⟩ := wave_decay hu (arc_norm hx.le (outerAngle c.p))
  exact outer_five_million hk (outer_scale_pos (show 0 < c.p from c.hp) hx hu) (h.outer_large hr hk)
    ha.le hb (outer_reciprocal hr.1 hx hu)

end Patterns.Weighted.AxisFlow
