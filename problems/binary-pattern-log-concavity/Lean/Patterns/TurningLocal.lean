import Patterns.TurningTransverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Each sufficiently late switch is a genuine corner

No assertion about the second order of the gap could by itself
exclude tangential contact. Here we use the derivative comparison
for adjacent lengths at the actual crossing weight.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Filter Topology Set

variable {P K N n : ℕ} {c : Center} {t a d z : ℝ} {v w : ℕ → ℝ}

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem best (hz : z ∈ Ioc t (t+d)) : Minimum c N z (bestLength N w z) :=
  h.minimum (Ioc_subset_Icc_self hz) (h.nextCuts.best hz.1)

theorem best_at (hz : z ∈ Ioc t (t+d)) (hn : Minimum c N z n) :
    bestValue c N w z = branch c n z :=
  ((h.best hz).2 n hn.1).antisymm (hn.2 _ (h.best hz).1)

theorem interval (hn : N ≤ n) (hz : z ∈ Ioo (w (n+1)) (w n)) :
    bestValue c N w z = branch c (n+1) z := by
  have hs : z ∈ Ioc t (t+d) :=
    ⟨(h.nextCuts.inside (n+1) (by omega)).1.trans hz.1,
      (hz.2.trans (h.nextCuts.inside n hn).2).le⟩
  exact h.best_at hs ((h.unique hn hz).mpr rfl)

theorem off (hn : N ≤ n) (hz : z ∈ Ioo (w (n+1)) (w n)) :
    DifferentiableAt ℝ (bestValue c N w) z := by
  have hs : z ∈ Icc t (t+d) :=
    ⟨((h.nextCuts.inside (n+1) (by omega)).1.trans hz.1).le,
      (hz.2.trans (h.nextCuts.inside n hn).2).le⟩
  apply (h.smooth hs (show N ≤ n+1 by omega)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  exact h.interval hn hy

theorem pair (hn : N ≤ n) :
    bestValue c N w =ᶠ[𝓝 (w (n+1))] fun y =>
      min (branch c (n+1) y) (branch c (n+2) y) := by
  have hu := h.nextCuts.anti n hn (n+1) (by omega)
  have hl := h.nextCuts.anti (n+1) (by omega) (n+2) (by omega)
  filter_upwards [Ioo_mem_nhds hl hu] with y hy
  have hz : y ∈ Ioc t (t+d) :=
    ⟨(h.nextCuts.inside (n+2) (by omega)).1.trans hy.1,
      (hy.2.trans (h.nextCuts.inside n hn).2).le⟩
  refine le_antisymm (le_min ((h.best hz).2 (n+1) (by omega))
    ((h.best hz).2 (n+2) (by omega))) ?_
  rcases le_or_gt (w (n+1)) y with h'|h'
  · have ht := h.nextCuts.between hn ⟨h',hy.2⟩
    rw [h.best_at hz (h.minimum (Ioc_subset_Icc_self hz) ht)]
    exact min_le_left _ _
  rw [h.interval (show N ≤ n+1 by omega) ⟨hy.1,h'⟩]
  exact min_le_right _ _

theorem tangent (hz : z ∈ Ioo t (t+d)) (hn : Minimum c N z n)
    (hd : DifferentiableAt ℝ (bestValue c N w) z) :
    deriv (branch c n) z = deriv (bestValue c N w) z := by
  have he := h.best_at (Ioo_subset_Ioc_self hz) hn
  have hm : IsLocalMin (fun y => branch c n y - bestValue c N w y) z := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    have hl : bestValue c N w y ≤ branch c n y :=
      (h.best (Ioo_subset_Ioc_self hy)).2 n hn.1
    simpa only [he,sub_self,sub_nonneg] using (sub_nonneg.mpr hl)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    ((h.smooth (Ioo_subset_Icc_self hz) hn.1).hasDerivAt.sub hd.hasDerivAt))

theorem corners : ∀ᶠ n in atTop, ¬DifferentiableAt ℝ (bestValue c N w) (w n) := by
  filter_upwards [h.transversal,eventually_ge_atTop N] with n hs hn
  intro hd
  have ht := h.nextCuts.inside n hn
  have hm := (h.shared hn).2
  have hl := h.tangent ht ((hm n).mpr (.inl rfl)) hd
  have hr := h.tangent ht ((hm (n+1)).mpr (.inr rfl)) hd
  exact hs.ne (hl.trans hr.symm)

end Ladder
end Patterns.Weighted.Turning
