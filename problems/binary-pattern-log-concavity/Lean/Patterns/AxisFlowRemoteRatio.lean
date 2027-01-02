import Patterns.AxisFlowRemoteTrial

/-!
# The comparison share and its profile

Keeping only the contribution from the mixing
variance gives a strict upper bound below 0.137.
The comparison uses an actual parameter independent
of the original lower cutoff.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_share (hz : 0 < z) (hx : 0 < x) (ht : x < 1)
    (he : remoteTest z x = 0) : Density.share 330 x z = 19/20 := by
  have hw := Density.words_pos (by decide : 0 < 330) hx ht
  have hd : 0 < Density.gap 330 z x := Density.gap_pos hx hz
  have hu : 1444*z*x^330 = 39*Density.words 330 x^2 := by
    unfold Density.words
    have hn := sub_pos.mpr ht
    rw [div_pow,← mul_div_assoc,eq_div_iff (by positivity)]
    unfold remoteTest at he
    conv_lhs => rw [show x^330=x^328*x^2 by rw [← pow_add]]
    linarith only [congrArg (fun a : ℝ => a*x^2) he]
  have hh := saddle_identity 330 hx hz
  change Density.words 330 x / Density.gap 330 z x = 19/20
  rw [div_eq_div_iff hd.ne' (by norm_num)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  linarith only [hu,hh]

theorem remote_compare (hz : 0 < z) (hx : 0 < x) (ht : x ≤ 4/5)
    (he : remoteTest z x = 0) : Density.profile 330 x z < 137/1000 := by
  have hp : (0:ℕ) < 330 := by decide
  have hu : x < 1 := by linarith only [ht]
  have hg : Density.geom x ≤ 4 := by
    rw [Density.geom,div_le_iff₀ (sub_pos.mpr hu)]
    linarith only [ht]
  have hm : Density.mean 330 x ≤ 4 := by
    apply le_trans _ hg
    unfold Density.mean
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
      (Density.geom_pos (pow_pos hx 330) (pow_lt_one₀ hx.le hu hp.ne')).le)
  have hd : 160 ≤ saddleLoss 330 x ∧ saddleLoss 330 x ≤ 164 := by
    unfold saddleLoss Density.cost
    norm_num [Nat.cast_ofNat]
    constructor <;> linarith only [hm,Density.mean_nonneg hp hx hu]
  have hh : 0 ≤ Density.slope 330 x (19/20) ∧ Density.slope 330 x (19/20) ≤ 18 := by
    rw [saddle_speed]
    norm_num
    constructor <;> linarith only [hd.1,hd.2,hg,Density.geom_pos hx hu]
  have hv : 0 ≤ fixedSpread 330 x (19/20) := by
    have ha := Density.geom_pos hx hu
    have hb := Density.variance_nonneg hp hx hu
    unfold fixedSpread
    positivity
  rw [Density.profile,remote_share hz hx hu he,div_lt_iff₀
    (Density.spread_pos hp hx hu (by norm_num) (by norm_num)),saddle_spread]
  linarith only [hv,pow_le_pow_left₀ hh.1 hh.2 2,pow_le_pow_left₀ (by norm_num) hd.1 2]

end Patterns.Weighted.AxisFlow
