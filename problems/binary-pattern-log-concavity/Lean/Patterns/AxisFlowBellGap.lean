import Patterns.AxisFlowBellCap

/-!
# A finite lower bound in terms of the pressure profile

The score can be any integer above the stated
threshold. Neither derivative of the row nor
a neighboring length comparison is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.bell_flat (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (he : 1/4 ≤ Density.share c.p x z) :
    Density.profile c.p x z < 10073/10000 := by
  have ht := hr.2.2.2.2.2.2.trans (FiniteAxis.le_flat (le_refl c.k) c.p z)
  have hb := h.bell_large hr hk he zero_le_one le_rfl (by rwa [one_mul])
  linarith only [hb]

theorem SaddlePoint.bell_after (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (he : 1/4 ≤ Density.share c.p x z)
    (hg : h.score < 944/1000) :
    Density.profile c.p x z < 9514/10000 := by
  have hs : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  have ht : h.score ≤ 9441/10000*scale 1 c.k := by
    apply hg.le.trans
    rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hs]
  linarith only [h.bell_large hr hk he (by norm_num : (0:ℝ) ≤ 9441/10000)
    (by norm_num) ht]

theorem SaddlePoint.bell_gap (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (he : 1/4 ≤ Density.share c.p x z)
    (hd : 73/10000 ≤ Density.profile c.p x z) :
    (Density.profile c.p x z-73/10000)*scale 1 c.k < c.gap z := by
  by_contra! hh
  rw [← h.score_eq (h.count_pos hr)] at hh
  have hb := h.bell_large hr hk he (sub_nonneg.mpr hd)
    (by linarith only [h.bell_flat hr hk he]) hh
  linarith only [hb]

end Patterns.Weighted.AxisFlow
