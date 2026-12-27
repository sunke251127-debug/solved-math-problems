import Patterns.AxisFlowBellForm

/-!
# A signed Gaussian model for the count integrand

First compare only the positive branch with
the Gaussian model. The second branch can be
retained exactly or bounded separately.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellTarget (q H e u : ℝ) := bellHeight e*bellModel u*(H*u^2-q)
def bellPoly (u : ℝ) := 18*u^4+50*u^2+20
def bellError (u x H : ℝ) := bellPoly u*x*(1+H)*bellWeight u

theorem bell_compare (hx : 0 ≤ x) (he : 0 ≤ bellHeight e) (hf : bellHeight e ≤ 1)
    (ha : ‖A-↑(bellHeight e*bellModel u)‖ ≤ (9*u^2+8)*x*bellWeight u)
    (hy : ‖Y‖ ≤ 2*(1+g^2)*(u^2+1))
    (hb : ‖Y-↑(g^2*u^2-q)‖ ≤ (8*u^2+2)*(1+g^2)*x) :
    ‖A*Y-↑(bellTarget q (g^2) e u)‖ ≤ bellError u x (g^2) := by
  have hu := (bell_weight u).1
  have hw := hu.trans_le (bell_weight u).2
  have ht : bellHeight e*bellModel u ≤ bellWeight u :=
    (mul_le_of_le_one_left hu.le hf).trans (bell_weight u).2
  have hd : A*Y-↑(bellTarget q (g^2) e u) =
      (A-↑(bellHeight e*bellModel u))*Y+
      ↑(bellHeight e*bellModel u)*(Y-↑(g^2*u^2-q)) := by
    rw [bellTarget,Complex.ofReal_mul (bellHeight e*bellModel u)]
    ring
  rw [hd]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (mul_nonneg he hu.le)]
  unfold bellError bellPoly
  linarith only [mul_le_mul ha hy (norm_nonneg _) (by positivity),
    mul_le_mul ht hb (norm_nonneg _) hw.le,
    show 0 ≤ (8*u^2+2)*x*(1+g^2)*bellWeight u by positivity]

variable {h : SaddlePoint c z x}

theorem BellWindow.comparison (b : BellWindow h t A B) (hq : 0 ≤ q) (hl : q ≤ 1)
    (d : ArcSide) :
    let u := waveSD c z x*t
    let H := focusDrift c z x^2
    let e := Density.share c.p x z
    ‖2*frameRead .curv .count d c z x t A B-(q:ℂ)*frameRead .mid .count d c z x t A B-
      ↑(bellTarget q H e u)‖ ≤ bellError u ((c.p:ℝ)*t) H := by
  obtain ⟨hy,hf,hj,hb⟩ := b.neighbor
  dsimp only
  rw [bell_form_eq]
  exact bell_compare b.band (le_trans (by norm_num) h.height_range.1) h.height_range.2
    b.leading (bell_form_norm hy hj hq hl)
    (bell_form_err b.band b.coord h.drift_pos.le hf hj hb hq hl)

end Patterns.Weighted.AxisFlow
