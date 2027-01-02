import Patterns.AxisFlowSaddleStart

/-!
# The positive radius for any prescribed speed above two

The upper endpoint is explicit. At the lower
endpoint the linear majorant applies. The positive
variance proves strict increase and uniqueness.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

theorem saddle_increasing (hp : 0 < p) (hz : 0 < z) :
    StrictMonoOn (AxisPressure.speed p z) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun _ h => (Density.slope_deriv hp h.1 h.2 hz).continuousAt.continuousWithinAt
  intro x hx
  have hh : x ∈ Ioo (0:ℝ) 1 := interior_subset hx
  obtain ⟨he,hu⟩ := Density.share_bounds hp hh.1 hh.2 hz
  unfold AxisPressure.speed
  rw [(Density.slope_deriv hp hh.1 hh.2 hz).deriv]
  exact div_pos (Density.spread_pos hp hh.1 hh.2 he hu) hh.1

theorem saddle_end (hp : 2 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    2+Density.geom x ≤ AxisPressure.speed p z x := by
  have hn : 0 < p := by omega
  obtain ⟨he,ht⟩ := Density.share_bounds hn hx hu hz
  have hc : 0 ≤ Density.cost p := by
    have hl : (2:ℝ) ≤ p := by exact_mod_cast hp
    unfold Density.cost
    linarith
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht.le) hc)).trans
    (le_add_of_nonneg_right (mul_nonneg he.le (Density.mean_nonneg hn hx hu)))

theorem saddle_radius (hp : 3 ≤ p) (hz : 0 < z) (hy : 2 < y) :
    ∃! x : ℝ, x ∈ Ioo (0:ℝ) 1 ∧ AxisPressure.speed p z x = y := by
  let b := (y-2)/(y-1)
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hu : b < 1 := (div_lt_one (by linarith : 0 < y-1)).mpr (by linarith)
  have ht : 2+Density.geom b = y := by
    rw [Density.geom,add_comm,← eq_sub_iff_add_eq]
    rw [div_eq_iff (by linarith : 1-b ≠ 0)]
    have he : b*(y-1)=y-2 := div_mul_cancel₀ _ (by linarith)
    linarith only [he]
  let L := 4+2*z*p
  have hL : 0 < L := by dsimp [L]; positivity
  let a := min b (min (1/2) ((y-2)/L))
  have ha : 0 < a := lt_min hb (lt_min (by norm_num) (div_pos (by linarith) hL))
  have hab : a ≤ b := min_le_left _ _
  have hw : a ≤ min (1/2) ((y-2)/L) := min_le_right _ _
  have hl : AxisPressure.speed p z a ≤ y := by
    refine (saddle_start hp ha (hw.trans (min_le_left _ _)) hz).trans ?_
    have he := (le_div_iff₀ hL).mp (hw.trans (min_le_right _ _))
    change 2+L*a ≤ y
    linarith only [he]
  have hc : ContinuousOn (AxisPressure.speed p z) (Icc a b) := fun u h =>
    (Density.slope_deriv (by omega : 0 < p) (ha.trans_le h.1) (h.2.trans_lt hu) hz).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab hc
    (show y ∈ Icc _ _ from ⟨hl,ht.ge.trans (saddle_end (by omega : 2 ≤ p) hb hu hz)⟩)
  have hm : x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_le hx.1,hx.2.trans_lt hu⟩
  exact ⟨x,⟨hm,he⟩,fun _ h => (saddle_increasing (by omega : 0 < p) hz).injOn h.1 hm
    (h.2.trans he.symm)⟩

end Patterns.Weighted.AxisFlow
