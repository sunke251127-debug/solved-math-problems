import Patterns.AxisFlowEntryRatio

/-!
# A whole interval outside the validity set

The loss bound is quadratic in the first eligible
odd index. Only one power is needed to control
the reference itself. Both endpoints are excluded.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem entry_reference (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hz : 0 ≤ z) (ht : z/(P:ℝ)^2 ≤ 10^32) :
    1-2/10^12 < reference P K z := by
  let j := firstOddAtLeast K
  have hj : 1000000000000000000 ≤ j := hk.trans (le_firstOddAtLeast K)
  have ho : j%2=1 := firstOddAtLeast_odd K
  have hs : scale 1 j ≤ 1 := by
    unfold scale
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hl : 0 ≤ loss j (z/(P:ℝ)^2) := by unfold loss; positivity
  have he := remote_loss hj ho (by positivity) ht
  have hu : (1000000000000000000:ℝ) ≤ j := by exact_mod_cast hj
  have hd : ((j:ℝ)+1)*loss j (z/(P:ℝ)^2) ≤ 1/10^12 := by
    linarith only [he,mul_le_mul_of_nonneg_right hu
      (mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) hl),mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) hl]
  apply lt_min
  · linarith only [remote_scale hk]
  change 1-2/10^12 < oddBranch P j z
  rw [oddBranch,oddGap]
  linarith only [hd,remote_scale hj,mul_le_mul_of_nonneg_right hs
    (mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) hl)]

theorem entry_forbidden (hp : 1 ≤ P) (hu : P ≤ 55)
    (hk : 1000000000000000000 ≤ K) (hz : 1187800 ≤ z)
    (ht : z ≤ 10^32*(P:ℝ)^2) : z ∉ valid P K := by
  intro hv
  have h := entry_reference hp hk (by linarith only [hz] : 0 ≤ z)
    ((div_le_iff₀ (by positivity)).mpr ht)
  linarith only [h,entry_ceiling hp hu hz hv]

theorem entry_window (hp : 1 ≤ P) (hu : P ≤ 55)
    (hk : 1000000000000000000 ≤ K) (hv : z ∈ valid P K)
    (ht : z < 506*((max P 55:ℕ):ℝ)^2) : z < 1187800 := by
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  rw [max_eq_right hu,Nat.cast_ofNat] at ht
  have hh : z ≤ 10^32*(P:ℝ)^2 := by
    linarith only [ht,show (1:ℝ) ≤ (P:ℝ)^2 from one_le_pow₀ hp']
  exact lt_of_not_ge fun he => entry_forbidden hp hu hk he hh hv

end Patterns.Weighted.AxisFlow
