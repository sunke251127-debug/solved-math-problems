import Patterns.AxisFlowHighRate

/-!
# From the first odd index to the actual slots

Keep the starting and actual indices separate.
The actual-to-starting ratio is below 1.081,
including the index offsets.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem FarCandidate.slot_limit (h : FarCandidate P K c z x b) :
    (slotsAt c:ℝ)+1 ≤ 1081/1000*((firstOddAtLeast K:ℝ)+1) := by
  have hh := (h.long h.must_be_long).2.2.2.1
  have hv : 25*((slotsAt c:ℝ)+2) < 27*((firstOddAtLeast K:ℝ)+2) := by
    exact_mod_cast hh
  have he : (1000000000000000000:ℝ) ≤ firstOddAtLeast K := by
    exact_mod_cast h.cutoff.trans (le_firstOddAtLeast K)
  linarith only [hv,he]

theorem FarCandidate.slots_square (h : FarCandidate P K c z x b) :
    (slotsAt c:ℝ)^2 ≤ 20000*(z/(P:ℝ)^2) := by
  have hh := pow_le_pow_left₀ (by positivity) h.slot_limit 2
  linarith only [hh,h.region.2.2.2.1,h.region.2.2.1,slots_pos c]

theorem FarCandidate.mean_single (h : FarCandidate P K c z x b) (m : Model Z)
    (hp : m.p=(P:ℝ)) (hz : m.z=z) :
    monomers (bare m) (slotsAt c) ≤ 133/100*(P:ℝ) := by
  obtain ⟨_,ho,hr,_⟩ := h.long h.must_be_long
  have hP := le_trans (by decide : 1 ≤ 18) h.region.1
  have hy := coord_mem hP h.data.weight.le
  have hm := mean_move (bare m) hp rfl (firstOddAtLeast_odd K) ho hr
  have hc := mean_coord (bare m) hp rfl (firstOddAtLeast_odd K)
  rw [hc,show (bare m).z=z from hz] at hm
  have ha := mul_le_mul_of_nonneg_right h.slot_limit (upper_pos hy (firstOddAtLeast K)).le
  have hb := mul_le_mul_of_nonneg_left h.iterate_upper (by norm_num : (0:ℝ) ≤ 1081/1000)
  have hv : (18:ℝ) ≤ P := by exact_mod_cast h.region.1
  have hh : ((slotsAt c:ℝ)+1)*upper (firstOddAtLeast K) (coord P z) ≤ 133/100*(P:ℝ) := by
    linarith only [ha,hb,hv]
  have hj : 0 < (firstOddAtLeast K:ℝ)+1 := by positivity
  apply le_of_mul_le_mul_left _ hj
  linarith only [hm,mul_le_mul_of_nonneg_left hh hj.le,mul_nonneg hj.le hy.1]

end Patterns.Weighted.AxisFlow
