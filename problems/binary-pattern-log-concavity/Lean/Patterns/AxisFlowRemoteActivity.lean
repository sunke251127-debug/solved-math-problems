import Patterns.AxisFlowRemoteLimits

/-!
# The first odd column at an exit

A low reference forces the odd branch to be active.
Most of the normalized loss must then be present at
the first odd index already.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_required (hj : 1000000000000000000 ≤ j) (ht : 0 ≤ t)
    (ha : oddGap j t < 137/1000) : 431/500 < (j:ℝ)*loss j t := by
  by_contra! hh
  have hn : (100000:ℝ) ≤ j := by exact_mod_cast (show 100000 ≤ j by omega)
  have he : 0 ≤ loss j t := by unfold loss; positivity
  have hl : 1379/10000 ≤ 1-((j:ℝ)+1)*loss j t := by
    linarith only [hh,mul_le_mul_of_nonneg_right hn he]
  rw [oddGap] at ha
  have hs := mul_le_mul (remote_scale hj).le hl (by norm_num) (by linarith only [remote_scale hj])
  linarith only [ha,hs]

theorem remote_active (hk : 1000000000000000000 ≤ K) (ht : 0 ≤ t)
    (ha : min (scale 1 K) (oddGap (firstOddAtLeast K) t) < 137/1000) :
    431/500 < (firstOddAtLeast K:ℝ)*loss (firstOddAtLeast K) t := by
  apply remote_required (hk.trans (le_firstOddAtLeast K)) ht
  by_contra! hh
  exact ha.not_ge (le_min (by linarith only [remote_scale hk]) hh)

theorem remote_product_cap (hp : 1 ≤ P) (hz : 0 ≤ z)
    (ho : j%2=1) (ha : 0 ≤ firstCoeff P j z) :
    let y := coord P z
    (1-y)*((j:ℝ)*lower j y)*((j:ℝ)*loss j (z/(P:ℝ)^2)) ≤ (P:ℝ)+1+upper j y := by
  have hh := remote_width_cap (coord_mem hp hz) (by omega : 1 ≤ j) ha
  have he := remote_width hp hz ho
  dsimp only at he ⊢
  rw [he] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
