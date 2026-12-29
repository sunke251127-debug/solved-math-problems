import Patterns.AxisFlowCentralTargets

/-!
# Approximation of the normalized amplitudes

The estimates below are simultaneous in the three
modes. The interval and the choice of the main root
are packaged by the central window.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

variable {h : SaddlePoint c z x}

theorem BellWindow.level_error (b : BellWindow h t A B)
    (hk : 1000000000000000000 ≤ c.k) (m : WaveMode) (o : ArcSide) :
    let u := waveSD c z x*t
    ‖centralLevel m o c z x t A B-modelLevel m o c z x u‖ ≤
      levelCost u*((c.p:ℝ)*t)*bellWeight u := by
  have hw := ((bell_weight (waveSD c z x*t)).1.trans_le (bell_weight _).2).le
  exact central_level_error b.coord b.band hw b.lead_norm b.leading
    (b.move_fit o) (central_move_norm o b.coord)
    (h.main_fit b.range hk o b.pos b.sector b.physical)
    (h.model_bend b.range hk o _) (b.edge hk) m

theorem BellWindow.step_error (b : BellWindow h t A B)
    (hk : 1000000000000000000 ≤ c.k) (m : WaveMode) :
    let u := waveSD c z x*t
    ‖centralStep m c z x t A B-modelStep m c z x u‖ ≤
      stepCost u*u*((c.p:ℝ)*t)*bellWeight u := by
  have hw := ((bell_weight (waveSD c z x*t)).1.trans_le (bell_weight _).2).le
  exact central_step_error b.coord b.band hw b.lead_norm b.leading
    (h.line_fit b.range hk b.pos b.sector b.physical) (h.model_gain b.range hk b.coord) m

end Patterns.Weighted.AxisFlow
