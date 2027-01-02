import Patterns.CriticalOrderFamily

/-!
# Optimal lengths and ties between consecutive switches

The interval argument is shared between a finite band and the
original family. All endpoints here are in the original weight.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

namespace Switches

variable {P K J : ℕ} {c : Center} {t : ℝ} (h : Switches P K c t)
  {wins : Center → ℝ → Prop}

/-- The exact list of all optimizers, eventually on the right. -/
def Identifies (wins : Center → ℝ → Prop) : Prop :=
  ∀ᶠ z in 𝓝[>] t, ∀ d, wins d z ↔ Target P K d ∧ h.Chosen z d.n

theorem ties (hi : h.Identifies wins) :
    ∀ᶠ n in atTop, ∀ d, wins d (h.swapWeight n) ↔ Target P K d ∧ (d.n = n ∨ d.n = n+1) := by
  filter_upwards [h.swap_limit.eventually (hi.and h.right),eventually_ge_atTop h.N]
    with n hh hn d
  rw [hh.1 d,h.at_swap hn hh.2]

theorem cells (hi : h.Identifies wins) :
    ∀ᶠ n in atTop, ∀ z ∈ Ioo (h.swapWeight (n+1)) (h.swapWeight n), ∀ d,
      wins d z ↔ Target P K d ∧ d.n = n+1 := by
  obtain ⟨y,hy,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hi.and h.right)
  have hw : Tendsto h.swapWeight atTop (𝓝 t) :=
    h.swap_limit.mono_right nhdsWithin_le_nhds
  filter_upwards [hw.eventually_lt_const hy,eventually_ge_atTop h.N]
    with n hy' hn z hz d
  have hh : z ∈ Ioo t y :=
    ⟨(h.swap_above (hn.trans (Nat.le_succ _))).trans hz.1,hz.2.trans hy'⟩
  rw [(hu hh).1 d,h.between hn (hu hh).2 hz]

theorem band (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (he : NoFixed P K J t) :
    h.Identifies (bandBest P K J) :=
  (h.eventual hk hj he).mono fun _ r => r.winners

theorem band_value (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (he : NoFixed P K J t) :
    (fun z => sInf (scores P K J z)) =ᶠ[𝓝[>] t] h.winningValue :=
  (h.eventual hk hj he).mono fun _ r => r.least.csInf_eq

theorem band_rate (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (he : NoFixed P K J t) :
    Tendsto (fun z => (sInf (scores P K J z)-reference P K z)/(parameter t h.e z)^(h.e+1))
      (𝓝[>] t) (𝓝 (-h.loss)) := by
  apply h.value_rate.congr'
  filter_upwards [h.band_value hk hj he] with z hz
  rw [show sInf (scores P K J z) = h.winningValue z from hz]

end Switches

end Patterns.Weighted.CriticalOrder
