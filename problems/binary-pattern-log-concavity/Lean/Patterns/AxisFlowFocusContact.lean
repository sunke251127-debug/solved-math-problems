import Patterns.AxisFlowFocusArithmetic

/-!
# A necessary linear inequality at a contact

A single linear combination of the middle and
curvature coordinates has a prescribed sign. The
argument needs only a positive central row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.focus_cap (h : SaddlePoint c z x) (hr : h.range)
    (hq : 0 ≤ q) (hb : q ≤ 1) (hg : h.score ≤ q*scale 1 c.k) (d : ArcSide) :
    2*(h.full d .count).curv ≤ q*(h.full d .count).mid := by
  rw [h.score_eq (h.count_pos hr)] at hg
  have ht := (h.panel d).focus h.weight.le (h.count_pos hr) hq hb hg
  rw [h.core_count hr d]
  change 2*(coreMass c z x*((h.panel d).basic c z (saddleScale c)).curv) ≤ _
  linarith only [mul_le_mul_of_nonneg_right ht (h.core_pos hr).le]

theorem SaddlePoint.focus_flat (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide) :
    2*(h.full d .count).curv ≤ (h.full d .count).mid := by
  have ht := hr.2.2.2.2.2.2.trans (FiniteAxis.le_flat (le_refl c.k) c.p z)
  simpa only [one_mul] using h.focus_cap hr zero_le_one le_rfl (by rwa [one_mul]) d

theorem SaddlePoint.focus_after (h : SaddlePoint c z x) (hr : h.range)
    (hg : h.score < 944/1000) (d : ArcSide) :
    2*(h.full d .count).curv ≤ 948/1000*(h.full d .count).mid := by
  apply h.focus_cap hr (by norm_num) (by norm_num) _ d
  apply hg.le.trans
  have hk : (278:ℝ) ≤ c.k := by exact_mod_cast hr.2.1
  rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hk]

end Patterns.Weighted.AxisFlow
