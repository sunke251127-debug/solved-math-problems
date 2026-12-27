import Patterns.AxisFlowWaveIntegral

/-!
# Factored integrands for every slope coordinate

Use the polynomial expression at any repeated
root. Elsewhere the same nine integrands split
into a difference of two factored contributions.
Exchanging the roots leaves the quotient unchanged.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem SaddlePoint.split_integrand (h : SaddlePoint c z x) (d : ArcSide)
    (hs : arcStep c.p X = A+B) (hz : (z:ℂ)*X^c.p = -(A*B)) (hn : A ≠ B)
    (w : WavePart) (m : WaveMode) :
    (A-B)*w.integrand m (h.panel d) c z X =
      w.contribution m d c z x X (A-B) A - w.contribution m d c z x X (B-A) B := by
  have ha := (h.panel d).scale_pos
  unfold WavePart.integrand
  rw [w.linear c _ _ (f:=fun i => m.input (h.panel d) c z i X)
    (g:=m.term d c z x X (A-B) A) (l:=m.term d c z x X (B-A) B)
    (fun i => h.split_wave d i hs hz hn m)]
  unfold WaveMode.term
  rw [w.at_term c ha,w.at_term c ha] <;> rfl

theorem SaddlePoint.factored (h : SaddlePoint c z x) (d : ArcSide)
    (hs : arcStep c.p X = A+B) (hz : (z:ℂ)*X^c.p = -(A*B)) (hn : A ≠ B)
    (w : WavePart) (m : WaveMode) :
    w.integrand m (h.panel d) c z X =
      (w.contribution m d c z x X (A-B) A - w.contribution m d c z x X (B-A) B)/(A-B) := by
  rw [eq_div_iff (sub_ne_zero.mpr hn),mul_comm]
  exact h.split_integrand d hs hz hn w m

end Patterns.Weighted.AxisFlow
