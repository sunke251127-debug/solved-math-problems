import Patterns.AxisFlowCentralBase

/-!
# Reconstructing a normalized frame reading

The identities hold for each pair of complex numbers.
Only the later bounds use the window hypotheses.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem central_div (A B D X : ℂ) : A*(B*(X/D))=A*(B/D)*X := by ring

theorem central_read (w : WavePart) (m : WaveMode) (o : ArcSide) (c : Center)
    (z x t : ℝ) (A B : ℂ) :
    (m.normalizer c z x:ℂ)*frameRead w m o c z x t A B =
      centralForm w (bellNeighbor c z x t A) (bellDiff (saddleScale c) (bellNeighbor c z x t A))
        (centralLevel m o c z x t A B) (centralStep m c z x t A B) := by
  simp only [frameRead,frameAmp]
  rw [central_div,central_form,← central_level,← central_step] <;> rfl

end Patterns.Weighted.AxisFlow
