import Patterns.AxisPressureFour
import Patterns.AxisPressureBootstrap
import Patterns.AxisPressureEntrance

/-!
# Separation between the two possible validity ranges

For P at least 55 and K at least 278, each weight in
the closed strip or beyond it with small drop has a strict
profile dip. No optimization or uniqueness of the density
minimizer occurs in this statement.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Low AxisBand Set

variable {p K : ℕ} {u c r z : ℝ}

def Dip (p K : ℕ) (z : ℝ) :=
  ∃ x ∈ Ioo (0:ℝ) 1, Density.profile p x z <
    min (scale 1 K) (oddGap (firstOddAtLeast K) (z/(p:ℝ)^2))

theorem Certificate.dip (h : Certificate 55 u c r) (hp : 55 ≤ p) (hk : 278 ≤ K)
    (hz : u ≤ z/(p:ℝ)^2) (hr : r ≤ 996/1000)
    (he : r ≤ oddGap (firstOddAtLeast K) (z/(p:ℝ)^2)) :
    Dip p K z := by
  have hp' : 0 < p := by omega
  obtain ⟨x,hx,hg⟩ := h.profile_bound hp ((le_div_iff₀ (by positivity)).mp hz)
  exact ⟨x,hx,hg.trans_le (le_min (hr.trans (scale_floor hk)) he)⟩

theorem strip (hp : 55 ≤ p) (hk : 278 ≤ K)
    (hz : 506 ≤ z/(p:ℝ)^2) (hu : z/(p:ℝ)^2 ≤ 756) :
    Dip p K z := by
  have ht : 0 ≤ z/(p:ℝ)^2 := by linarith
  rcases le_total (z/(p:ℝ)^2) 600 with h|h
  · exact first_trial.dip hp hk hz (by norm_num) (at_first hk ht h)
  rcases le_total (z/(p:ℝ)^2) 702 with h'|h'
  · exact second_trial.dip hp hk h (by norm_num) (at_second hk ht h')
  exact third_trial.dip hp hk h' (by norm_num) (at_third hk ht hu)

theorem after_strip (hp : 55 ≤ p) (hk : 278 ≤ K)
    (hz : 756 ≤ z/(p:ℝ)^2) (hd : drop p (firstOddAtLeast K) z ≤ 1/4) :
    Dip p K z :=
  fourth_trial.dip hp hk hz (by norm_num) (at_fourth hk hz hd)

theorem early_drop (hp : 1 ≤ p) (hk : 278 ≤ K)
    (hz : 0 < z) (hu : z/(p:ℝ)^2 ≤ 506) :
    drop p (firstOddAtLeast K) z < 3/100 :=
  below_entrance (by positivity) hu (first_ge hk) (firstOddAtLeast_odd K)

end Patterns.Weighted.AxisPressure
