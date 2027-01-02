import Patterns.AxisFlowWaveSafe

/-!
# Absorbing the standard deviation in the tail estimate

The full spread is bounded by three
times the square of the width. Its square
root times the geometric attenuation width
grows at most linearly in the score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveSD (c : Center) (z x : ℝ) :=
  saddleScale c*Real.sqrt (Density.spread c.p x (Density.share c.p x z))

theorem SaddlePoint.spread_upper (h : SaddlePoint c z x) (hr : h.range) :
    Density.spread c.p x (Density.share c.p x z) ≤ 3*(c.p:ℝ)^2 := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hp : 0 < c.p := (show 0 < c.p from c.hp)
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu h.weight
  have hl : Density.share c.p x z*(1-Density.share c.p x z^2) ≤ 1 := by
    linarith only [hf,mul_nonneg he.le (sq_nonneg (Density.share c.p x z))]
  have hd : saddleLoss c.p x ≤ (c.p:ℝ) := by
    unfold saddleLoss Density.cost
    linarith only [Density.mean_nonneg hp hx hu,Nat.cast_nonneg (α:=ℝ) c.p]
  have hg := Density.geom_pos hx hu
  have ht := h.geom_bound hr
  have hw := mul_le_mul (show Density.geom x ≤ (c.p:ℝ) by linarith only [ht])
    ht (by positivity) (by positivity)
  rw [saddle_spread]
  linarith only [hw,fixed_spread_upper hp hx hu h.weight,
    mul_le_mul_of_nonneg_right hl (sq_nonneg (saddleLoss c.p x)),
    pow_le_pow_left₀ h.loss.le hd 2]

theorem SaddlePoint.sd_pos (h : SaddlePoint c z x) : 0 < waveSD c z x := by
  have hp : 0 < c.p := (show 0 < c.p from c.hp)
  obtain ⟨he,hf⟩ := Density.share_bounds hp h.center.1.1 h.center.1.2 h.weight
  exact mul_pos (saddle_scale_pos c) (Real.sqrt_pos.mpr
    (Density.spread_pos hp h.center.1.1 h.center.1.2 he hf))

theorem SaddlePoint.sd_bound (h : SaddlePoint c z x) (hr : h.range) :
    waveSD c z x ≤ ((c.k:ℝ)+3)*c.p/4 := by
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  have hk : 278 ≤ (c.k:ℝ) := by exact_mod_cast hr.2.1
  have hs : 8*saddleScale c ≤ (c.k:ℝ)+3 := by
    have hu := (wave_order c (i:=c.k+1) le_rfl).2.2
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hu,hk,saddle_scale_sq c,mul_le_mul_of_nonneg_right hk
      (Nat.cast_nonneg (α:=ℝ) c.k)]
  have ht : Real.sqrt (Density.spread c.p x (Density.share c.p x z)) ≤ 2*(c.p:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [h.spread_upper hr,sq_nonneg (c.p:ℝ)]⟩
  unfold waveSD
  linarith only [mul_le_mul_of_nonneg_left ht (saddle_scale_pos c).le,
    mul_le_mul_of_nonneg_right hs hp.le]

end Patterns.Weighted.AxisFlow
