import Patterns.ExcessTransfer
import Patterns.DimerSignOptimal

/-!
# Discharging the growing-excess hypothesis

For three-bit patterns the joint large-score and large-excess
rate is at most zero. Thus the only input still needed for
the unrestricted tail is the estimate for longer patterns.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter

variable {K : ℕ}

theorem growing (K : ℕ) : Growing K := by
  intro z c hz hk hm hc b hb
  have hx := DimerSign.growing (c:=c) hk hm (fun i => (hc i).1)
    (lt_trans (by norm_num : (0:ℝ) < 2/3) hb)
  filter_upwards [hx,hz.eventually (eventually_gt_atTop (0:ℝ))] with i hi hu
  exact hi _ hu

theorem transfer (hl : Recovery.Estimate 2 K) : Recovery.Estimate 1 K :=
  (estimate_iff hl).mpr (growing K)

end Patterns.Weighted.Excess
