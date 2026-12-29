import Patterns.AxisFlowEdgeNarrow
import Patterns.AxisFlowTripleGap

/-!
# A lower bound for the total spread from any support offset

This form also applies to width three, where the
scaled radius alone can be very small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem SaddleAt.total_lower (h : SaddleAt c z x) (hp : 2 ≤ c.p)
    (hk : 1000000000000000000 ≤ c.k) (hz : 0 < z) (ht : z ≤ 1187800)
    (hd : n ≤ 10000000) (hn : 2*c.k+n < c.n) :
    (n:ℝ) < 2+2*waveSD c z x^2 := by
  rw [h.total_spread hz]
  rcases le_total (Density.spread c.p x (Density.share c.p x z)) (1/50000) with hv|hv
  · have hl := narrow_speed hp h.1.1 h.1.2 hz ht hv
    have hh : c.n ≤ usable c+1 := by unfold usable offset; split <;> omega
    have hh' : 2*(c.k:ℝ)+n < (usable c:ℝ)+1 := by exact_mod_cast (hn.trans_le hh)
    obtain ⟨h₁,h₂,h₃⟩ := slot_range c
    have hr : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
      exact_mod_cast (show slotsAt c ≤ c.k+1 by omega)
    linarith only [hh',h.balance,hr,mul_le_mul_of_nonneg_right hl (slots_pos c).le]
  have hs : (1000000000000000000:ℝ) ≤ slotsAt c := by
    exact_mod_cast hk.trans (slot_range c).1
  have hh : (n:ℝ) ≤ 10000000 := by exact_mod_cast hd
  linarith only [hs,hh,mul_le_mul_of_nonneg_left hv (slots_pos c).le]

theorem SaddleAt.three (h : SaddleAt c z x) (hp : c.p=3)
    (hk : 1000000000000000000 ≤ c.k) (hz : 0 < z) (ht : z ≤ 1187800)
    (hg : c.gap z ≤ 1) :
    2*c.k+100000 < c.n ∧ 49000 < waveSD c z x^2 := by
  have hn : 2*c.k+100000 < c.n :=
    lt_of_not_ge fun hh => hg.not_gt (edge_three hp hk hz.le hh)
  have hh := h.total_lower (n:=100000) (by omega) hk hz ht (by decide) hn
  norm_num at hh
  exact ⟨hn,by linarith only [hh]⟩

end Patterns.Weighted.AxisFlow
