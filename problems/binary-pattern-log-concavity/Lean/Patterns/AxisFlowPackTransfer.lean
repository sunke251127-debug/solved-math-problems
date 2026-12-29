import Patterns.AxisFlowPackActivity
import Patterns.AxisFlowPackCoefficients

/-!
# Recovering the analytic factors

The positive coefficient and the displacement term have
a common scale. The homogeneous square-share identity
absorbs the remaining squared tail.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {p : ℕ} {g x y u z t e a b w k d m r l : ℝ}

theorem Point.energy_eq (h : Point p x u y) :
    energy p u y = 2048*u^2*baseline p (Density.geom x) := by
  rw [energy,← h.ratio,baseline]
  ring

theorem Point.offset_eq (h : Point p x u y) :
    offset p u y = 2*u*tail p u y*saddleLoss p x := by
  have he := h.total
  unfold offset saddleLoss Density.cost Density.mean
  linear_combination 2*(p:ℝ)*u*he + 2*tail p u y*h.ratio

theorem Point.scale_eq (h : Point p x u y) :
    scale p u y = 2048*u^2*(p:ℝ)^2*(1+Density.geom (x^p))*tail p u y := by
  rw [scale,h.total]
  ring

theorem Point.first_eq (h : Point p x u y) (he : e^2*level p u y t = tail p u y^2) :
    firstTerm p u y t = 2048*u^2*level p u y t*
      (baseline p (Density.geom x)+e^2*saddleLoss p x^2) := by
  dsimp only [firstTerm]
  rw [h.energy_eq,h.offset_eq]
  unfold level at he ⊢
  linear_combination -2048*u^2*saddleLoss p x^2*he

theorem Point.second_eq (h : Point p x u y) (t : ℝ) :
    secondTerm p u y t =
      2048*u^2*level p u y t*tail p u y*(p:ℝ)^2*(1+Density.geom (x^p)) := by
  dsimp only [secondTerm]
  rw [h.scale_eq,level]
  ring

end Packed
end Patterns.Weighted.AxisFlow
