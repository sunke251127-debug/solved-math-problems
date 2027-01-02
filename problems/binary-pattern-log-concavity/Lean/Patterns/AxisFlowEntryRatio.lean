import Patterns.AxisFlowEntryVariance

/-!
# A density strictly below the compact reference

An admissible comparison pattern of width 55
suffices for every smaller starting parameter.
No global optimization over radii is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem entry_ratio (hz : 0 < z) (hx : 0 < x) (ht : x ≤ 24/31)
    (he : entryTest z x=0) : Density.profile 55 x z < 99999/100000 := by
  have hp : (0:ℕ) < 55 := by decide
  have hu : x < 1 := by linarith only [ht]
  have hg := (Density.geom_pos hx hu).le
  have hm := Density.mean_nonneg hp hx hu
  have hh : Density.mean 55 x ≤ Density.geom x := by
    unfold Density.mean
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
      (Density.geom_pos (pow_pos hx 55) (pow_lt_one₀ hx.le hu hp.ne')).le)
  have hd : 53/2-Density.geom x ≤ saddleLoss 55 x ∧ saddleLoss 55 x ≤ 53/2 := by
    unfold saddleLoss Density.cost
    rw [Nat.cast_ofNat]
    constructor <;> linarith only [hm,hh]
  have hs : 0 ≤ 57/2+Density.geom x-3493/4000*saddleLoss 55 x := by
    linarith only [hg,hd.2]
  rw [Density.profile,entry_share hz hx hu he,div_lt_iff₀
    (Density.spread_pos hp hx hu (by norm_num) (by norm_num)),saddle_spread,
    fixedSpread,saddle_speed,Nat.cast_ofNat,show (55:ℝ)/2+1=57/2 by norm_num]
  exact entry_margin hg (entry_geom hx ht).1 hd.1 (entry_variance hx ht) hs

theorem entry_ceiling (hp : 1 ≤ P) (hu : P ≤ 55) (hz : 1187800 ≤ z)
    (hv : z ∈ valid P K) : reference P K z < 99999/100000 := by
  obtain ⟨x,hx,ht,he⟩ := entry_root hz
  have hn : 0 < z := by linarith only [hz]
  have h := valid_profile hp hn hv hu (show x ∈ Ioo (0:ℝ) 1 from
    ⟨hx,by linarith only [ht]⟩)
  exact h.trans_lt (entry_ratio hn hx ht he)

end Patterns.Weighted.AxisFlow
