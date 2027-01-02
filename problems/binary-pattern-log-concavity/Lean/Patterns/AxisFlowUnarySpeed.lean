import Patterns.AxisFlowUnaryGap
import Patterns.AxisFlowSmallReserve

/-!
# Total spread at width one

The width-one saddle approaches speed 3/2. For
activities at least one, the squared share is at most
one fifth, so five times the spread covers twice
the excess speed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_speed (hx : 0 < x) (hu : x < 1) (hz : 1 ≤ z) :
    2*AxisPressure.speed 1 z x ≤ 3+5*Density.spread 1 x (Density.share 1 x z) := by
  have hw := zero_lt_one.trans_le hz
  have he := (Density.share_bounds (by decide : 0 < 1) hx hu hw).1
  have hh : Density.share 1 x z^2 ≤ 1/5 := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [share_one_identity hx hu hw,mul_le_mul_of_nonneg_right
      (hu.le.trans hz) (sq_nonneg (Density.share 1 x z))]
  have hl : saddleLoss 1 x = -(1/2) := by
    simp only [saddleLoss,Density.cost,Density.mean,pow_one,Nat.cast_one]
    ring
  have ha := spread_split (by decide : 1 ≤ 1) hx hu he.le
  rw [hl] at ha
  rw [speed_one]
  linarith only [ha,Density.geom_pos hx hu,mul_le_mul_of_nonneg_left hh he.le]

theorem SaddleAt.one (h : SaddleAt c z x) (hp : c.p=1)
    (hk : 1000000000000000000 ≤ c.k) (hz : 1 ≤ z) (ht : z ≤ 1187800)
    (hg : c.gap z ≤ 1) :
    3*c.k+6000 < 2*c.n ∧ 1199 < waveSD c z x^2 := by
  have hw := zero_lt_one.trans_le hz
  have hn : 3*c.k+6000 < 2*c.n :=
    lt_of_not_ge fun hh => hg.not_gt (edge_one hp hk hw.le ht hh)
  refine ⟨hn,?_⟩
  have hh : c.n ≤ usable c+1 := by unfold usable offset; split <;> omega
  have ha : 3*(c.k:ℝ)+6000 < 2*((usable c:ℝ)+1) := by
    exact_mod_cast (show 3*c.k+6000 < 2*(usable c+1) by omega)
  obtain ⟨h₁,h₂,h₃⟩ := slot_range c
  have hr : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
    exact_mod_cast (show slotsAt c ≤ c.k+1 by omega)
  have hb := h.balance
  rw [hp] at hb
  rw [h.total_spread hw,hp]
  linarith only [ha,hr,hb,mul_le_mul_of_nonneg_right
    (unary_speed h.1.1 h.1.2 hz) (slots_pos c).le]

end Patterns.Weighted.AxisFlow
