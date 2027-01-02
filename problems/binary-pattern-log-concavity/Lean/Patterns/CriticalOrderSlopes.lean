import Patterns.CriticalOrderWindow
import Patterns.TurningCorners

/-!
# Derivative jumps persist at every order

The tests have nonzero weight slope even when several coefficients
in reciprocal length vanish. Derivatives are in the original weight,
so no differentiation through its fractional power is needed.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology Set

namespace Switches

variable {P K n : ℕ} {c : Center} {t z : ℝ} (h : Switches P K c t)

theorem fail_limit : Tendsto h.failWeight atTop (𝓝[>] t) := by
  have hv : Tendsto h.v atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.firstCuts.limit,
      (eventually_ge_atTop h.N).mono fun n hn => (h.firstCuts.inside n hn).1⟩
  exact (weight_right t h.order_pos).comp hv

theorem first_slope :
    Tendsto (fun n : ℕ => (n:ℝ) * deriv (excess P K c n) (h.failWeight n)) atTop (𝓝 (-h.a)) :=
  h.rate.first_slope h.target h.root_pos h.root h.fail_limit

theorem next_slope :
    Tendsto (fun n : ℕ => (n:ℝ)*(n+1) * deriv (delta c n) (h.swapWeight n))
      atTop (𝓝 (-h.a)) :=
  h.rate.next_slope h.root_pos (h.swap_limit.mono_right nhdsWithin_le_nhds)

theorem smooth (hz : h.Near z) (hn : h.N ≤ n) :
    DifferentiableAt ℝ (branch c n) z :=
  center_smooth (c:=resize c n (h.start.trans_le hn)) (h.live hz hn)

theorem transversal :
    ∀ᶠ n in atTop, deriv (branch c n) (h.swapWeight n) <
      deriv (branch c (n+1)) (h.swapWeight n) := by
  filter_upwards [h.next_slope.eventually_lt_const (neg_neg_of_pos h.rate.pos),
    h.swap_limit.eventually h.right,eventually_ge_atTop h.N] with n hg hz hn
  have he := ((h.smooth hz hn).hasDerivAt.sub
    (h.smooth hz (hn.trans (Nat.le_succ _))).hasDerivAt).deriv
  apply sub_neg.mp
  rw [← he]
  exact neg_of_mul_neg_right hg (by positivity)

theorem best_at (hz : h.Near z) (hn : Minimum c h.N z n) :
    h.winningValue z = branch c n z :=
  ((h.minimizes hz).2 n hn.1).antisymm (hn.2 _ (h.minimizes hz).1)

theorem tangent (hz : ∀ᶠ y in 𝓝 z, h.Near y) (hn : Minimum c h.N z n)
    (hd : DifferentiableAt ℝ h.winningValue z) :
    deriv (branch c n) z = deriv h.winningValue z := by
  have he := h.best_at hz.self_of_nhds hn
  have hm : IsLocalMin (fun y => branch c n y - h.winningValue y) z := by
    filter_upwards [hz] with y hy
    have hl : h.winningValue y ≤ branch c n y := (h.minimizes hy).2 n hn.1
    simpa only [he,sub_self,sub_nonneg] using (sub_nonneg.mpr hl)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    ((h.smooth hz.self_of_nhds hn.1).hasDerivAt.sub hd.hasDerivAt))

theorem corners :
    ∀ᶠ n in atTop, ¬DifferentiableAt ℝ h.winningValue (h.swapWeight n) := by
  filter_upwards [h.transversal,h.swap_limit.eventually (open_right h.right),
    eventually_ge_atTop h.N] with n hs hz hn
  intro hd
  have hl := h.tangent hz ((h.tie (m:=n) hn).mpr (.inl rfl)) hd
  have hr := h.tangent hz ((h.tie (m:=n+1) hn).mpr (.inr rfl)) hd
  exact hs.ne (hl.trans hr.symm)

end Switches

end Patterns.Weighted.CriticalOrder
