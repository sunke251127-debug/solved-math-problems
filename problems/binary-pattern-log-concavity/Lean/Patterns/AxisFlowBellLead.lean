import Patterns.AxisFlowBellFactor

/-!
# A Gaussian approximation for the leading coefficient

Keep a Gaussian factor in the error term.
The pressure profile does not occur in the
bound for this coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellLead (c : Center) (z x t : ℝ) (A B : ℂ) :=
  A^(slotsAt c-1)*bellFactor c z x t A B

variable {h : SaddlePoint c z x}

theorem BellWindow.damped (b : BellWindow h t A B) :
    ‖A^(slotsAt c-1)‖ ≤ bellWeight (waveSD c z x*t) := by
  rw [norm_pow]
  have hr := b.range.2.1.trans (slot_range c).1
  have hh := h.bell_root b.range b.pos (by linarith only [b.narrow]) b.absolute b.pair
  have ht := b.pos
  exact (bell_total_power (by omega : 6 ≤ slotsAt c) (by positivity) b.narrow
    (by positivity) (mul_div_cancel₀ _ (slots_pos c).ne') (h.bell_spread b.range t) hh).1

theorem bell_lead (hq : 0 ≤ q) (hl : q ≤ 1)
    (ha : ‖A‖ ≤ bellWeight u) (hf : ‖X-(q:ℂ)‖ ≤ 7*x)
    (hp : ‖A-(bellModel u:ℂ)‖ ≤ (9*u^2+1)*x*bellWeight u) :
    ‖A*X-↑(q*bellModel u)‖ ≤ (9*u^2+8)*x*bellWeight u := by
  have hw := (bell_weight u).1.trans_le (bell_weight u).2
  have he : A*X-↑(q*bellModel u) =
      A*(X-q)+(q:ℂ)*(A-(bellModel u:ℂ)) := by push_cast; ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg hq]
  linarith only [hp,mul_le_mul ha hf (norm_nonneg _) hw.le,
    mul_le_of_le_one_left (norm_nonneg (A-(bellModel u:ℂ))) hl]

theorem BellWindow.leading (b : BellWindow h t A B) :
    let u := waveSD c z x*t
    ‖bellLead c z x t A B-↑(bellHeight (Density.share c.p x z)*bellModel u)‖ ≤
      (9*u^2+8)*((c.p:ℝ)*t)*bellWeight u :=
  bell_lead (le_trans (by norm_num) h.height_range.1) h.height_range.2
    b.damped b.factor b.power

end Patterns.Weighted.AxisFlow
