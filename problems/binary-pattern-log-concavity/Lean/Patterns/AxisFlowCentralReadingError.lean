import Patterns.AxisFlowCentralCoefficients

/-!
# A single polynomial for all nine errors

The product of the linear coefficient and the
linear part of the step is absorbed into the same
quadratic weight as the level.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem central_cost (u : ℝ) :
    2*(1+u^2)*levelCost u+12*(1+u^2)*(1+u^2)+
      (2*(1+u)*stepCost u*u+8*(1+u)*u) ≤ centralCost u := by
  have hh : (1+u)*u ≤ 2*(1+u^2) := by linarith only [sq_nonneg (u-1/2)]
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*stepCost u+8 by unfold stepCost; positivity)
  unfold levelCost stepCost centralCost
  unfold stepCost at he
  linarith only [he,sq_nonneg u,show 0 ≤ u^4 by positivity]

theorem CentralNear.form (h : CentralNear Y Z X u v) (hw : 0 ≤ w)
    (hf : ‖F-A‖ ≤ levelCost u*v*w) (hj : ‖J-B‖ ≤ stepCost u*u*v*w)
    (ha : ‖A‖ ≤ (1+u^2)*w) (hb : ‖B‖ ≤ u*w) (i : WavePart) :
    ‖centralForm i Y Z F J-centralForm i 1 X A B‖ ≤ centralCost u*v*w := by
  obtain ⟨hl,hd⟩ := h.left i
  obtain ⟨hr,he⟩ := h.right i
  rw [centralForm,centralForm,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  linarith only [central_product hl hf hd ha,central_product hr hj he hb,
    mul_le_mul_of_nonneg_right (central_cost u) (mul_nonneg h.band hw)]

theorem BellWindow.uniform {h : SaddlePoint c z x} (b : BellWindow h t A B)
    (hk : 1000000000000000000 ≤ c.k) (m : WaveMode) (o : ArcSide) (i : WavePart) :
    let u := waveSD c z x*t
    ‖(m.normalizer c z x:ℂ)*frameRead i m o c z x t A B-centralModel i m o c z x u‖ ≤
      centralCost u*((c.p:ℝ)*t)*bellWeight u := by
  have hw := ((bell_weight (waveSD c z x*t)).1.trans_le (bell_weight _).2).le
  obtain ⟨ha,hb⟩ := h.model_size b.range hk b.coord m o
  dsimp only
  rw [central_read,centralModel]
  exact (b.central_near hk).form hw (b.level_error hk m o) (b.step_error hk m) ha hb i

end Patterns.Weighted.AxisFlow
