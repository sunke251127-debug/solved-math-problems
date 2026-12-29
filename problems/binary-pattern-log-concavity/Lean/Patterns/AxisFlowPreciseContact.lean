import Patterns.AxisFlowRadialLower

/-!
# A necessary error for either type of contact

Measure each error in the direction that matters for
the local comparison. The estimates have to hold on the
same center as the one selected by the two failures.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Switch Low

variable {P K J j n : ℕ} {c : Center} {x y z w b : ℝ}

def SaddlePoint.discrepancy (h : SaddlePoint c z x) : Prop :=
  (z/(c.p:ℝ)^2 < 506 ∧ 966/1000 < h.score ∧ h.signedBound .before < 1/10^12 ∧
    7/2500 < saddlePrediction c z x-h.signedBound .before) ∨
  (h.score < 944/1000 ∧ (h.score < 0 ∨ z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36) ∧
    1/4 < h.signedBound .after ∧ 17/200 < h.signedBound .after-saddlePrediction c z x)

theorem Tight.precise (h : Tight P K z c) (hp : 1 ≤ P)
    (hk : 1000000000000000000 ≤ K) (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z)
    (hf : fall c.gap z < 1/10^12 ∨ 1/4 < fall c.gap z) :
    ∃ x, ∃ H : SaddlePoint c z x, H.range ∧ H.discrepancy := by
  have hk' : 278 ≤ K := by omega
  have hl := h.below hp hk' ha
  have hs : 2 ≤ c.k := (by norm_num : 2 ≤ 278).trans h.1.2.1
  rcases h.2 with ⟨hu,ht,_⟩|⟨hu,ht,_⟩
  · obtain ⟨x,H,hr⟩ := saddle_range hp hk' hu h.1 hl
    have hm := (H.panel .before).bound_lower hu hs H.weight (saddle_scale_pos c) H.signs.1.le
    have hv : H.signedBound .before < 1/10^12 :=
      hm.trans_lt (hf.resolve_right (by linarith only [ht.2.2.1]))
    have hw := (H.slope_prediction hr (hk.trans hu.2.2.1.1.2)).2 ht.1
    exact ⟨x,H,hr,.inl ⟨ht.1,ht.2.1.trans_eq (H.score_eq hu.rows.2.1).symm,hv,
      by linarith only [hw,hv]⟩⟩
  obtain ⟨x,H,hr⟩ := saddle_range hp hk' hu h.1 hl
  have hm := (H.panel .after).bound_upper hu hs H.weight (saddle_scale_pos c) H.signs.2.le
  have hv : 1/4 < H.signedBound .after := ht.2.1.trans_le hm
  have hw := (H.slope_prediction hr (hk.trans hu.2.2.1.1.2)).1
  refine ⟨x,H,hr,.inr ⟨?_,?_,hv,by linarith only [hw,hv]⟩⟩
  · rw [H.score_eq hu.rows.2.1]
    exact ht.1
  rw [H.score_eq hu.rows.2.1]
  exact ht.2.2.2

end Patterns.Weighted.AxisFlow
