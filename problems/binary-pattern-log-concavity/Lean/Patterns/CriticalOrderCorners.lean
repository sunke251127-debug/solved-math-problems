import Patterns.CriticalOrderGlobal
import Patterns.CriticalOrderSlopes

/-!
# Exactly the switch weights are corners

The local minimum is a smooth branch away from a cut and a
minimum of two smooth branches near a cut. These statements
transfer to any function equal to the winning value on the right.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

namespace Switches

variable {P K J n : ℕ} {c : Center} {t z : ℝ} (h : Switches P K c t)

theorem at_weight (hn : h.N ≤ n) :
    h.bestLengthAt (h.swapWeight n) = n := by
  rw [bestLengthAt,swapWeight,parameter_eq t h.order_pos (h.inside hn).1.le]
  exact (h.turn (h.inside hn).1).unique (h.nextCuts.tie hn)

theorem location (hz : t < z) : Turn h.N h.swapWeight z (h.bestLengthAt z) := by
  have hp := parameter_pos h.e hz
  have ht := h.turn hp
  have hs (m : ℕ) (hm : h.N ≤ m) (hlt : m < h.bestLengthAt z) : z < h.swapWeight m := by
    have hh := (weight_strict t h.order_pos hp.le (h.inside hm).1.le).mpr (ht.strict m hm hlt)
    rwa [weight_eq h.order_pos hz.le] at hh
  refine ⟨⟨ht.large,le_of_not_gt fun hl => ?_,fun m hm hl => (hs m hm hl).le⟩,hs⟩
  · apply ht.lower.not_gt
    apply (weight_strict t h.order_pos hp.le (h.inside ht.large).1.le).mp
    rw [weight_eq h.order_pos hz.le]
    exact hl

theorem interval (hn : h.N ≤ n) (hz : h.Near z)
    (hi : z ∈ Ioo (h.swapWeight (n+1)) (h.swapWeight n)) :
    h.winningValue z = branch c (n+1) z :=
  h.best_at hz ((h.choices hz).mpr ((h.between hn hz hi).mpr rfl))

theorem off (hn : h.N ≤ n) (hz : ∀ᶠ y in 𝓝 z, h.Near y)
    (hi : z ∈ Ioo (h.swapWeight (n+1)) (h.swapWeight n)) :
    DifferentiableAt ℝ h.winningValue z := by
  apply (h.smooth hz.self_of_nhds (hn.trans (Nat.le_succ _))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hi.1 hi.2,hz] with y hy hh
  exact h.interval hn hh hy

theorem pair (hn : h.N ≤ n) (hz : ∀ᶠ y in 𝓝 (h.swapWeight (n+1)), h.Near y) :
    h.winningValue =ᶠ[𝓝 (h.swapWeight (n+1))] fun y =>
      min (branch c (n+1) y) (branch c (n+2) y) := by
  have hu := h.swap_anti hn (Nat.lt_succ_self _)
  have hn' := hn.trans (Nat.le_succ _)
  have hl := h.swap_anti hn' (Nat.lt_succ_self _)
  filter_upwards [Ioo_mem_nhds hl hu,hz] with y hy hh
  refine le_antisymm (le_min ((h.minimizes hh).2 _ hn')
    ((h.minimizes hh).2 _ (hn'.trans (Nat.le_succ _)))) ?_
  rcases lt_trichotomy (h.swapWeight (n+1)) y with hi|hi|hi
  · rw [h.interval hn hh ⟨hi,hy.2⟩]
    exact min_le_left _ _
  · subst y
    rw [h.best_at hh ((h.tie (m:=n+1) hn').mpr (.inl rfl))]
    exact min_le_left _ _
  rw [h.interval hn' hh ⟨hy.1,hi⟩]
  exact min_le_right _ _

def Corners (g : ℝ → ℝ) :=
  ∀ᶠ z in 𝓝[>] t, ContinuousAt g z ∧
    (¬DifferentiableAt ℝ g z ↔ ∃ n ≥ h.N, z = h.swapWeight n)

theorem description : h.Corners h.winningValue := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h.corners
  filter_upwards [h.best_grows.eventually (eventually_gt_atTop (max M h.N)),
    open_right h.right] with z hn hz
  obtain ⟨i,hi⟩ : ∃ i, h.bestLengthAt z = i+1 :=
    ⟨h.bestLengthAt z - 1,by omega⟩
  have hs := hz.self_of_nhds
  have ht := h.location hs.2
  rw [hi] at ht
  have hl : h.N ≤ i := by omega
  have h₁ := ht.strict i hl (by omega)
  have h₂ : ∀ n ≥ h.N, z = h.swapWeight n → M ≤ n := by
    intro n hn' he
    have hh := h.at_weight hn'
    rw [← he] at hh
    omega
  rcases ht.lower.eq_or_lt with he|he
  · subst z
    have hc : ContinuousAt (fun y => min (branch c (i+1) y) (branch c (i+2) y))
        (h.swapWeight (i+1)) :=
      (h.smooth hs (by omega : h.N ≤ i+1)).continuousAt.min
        (h.smooth hs (by omega : h.N ≤ i+2)).continuousAt
    exact ⟨hc.congr (h.pair hl hz).symm,fun _ => ⟨i+1,by omega,rfl⟩,
      fun _ => hM (i+1) (by omega)⟩
  have hd := h.off hl hz ⟨he,h₁⟩
  refine ⟨hd.continuousAt,fun hn' => (hn' hd).elim,?_⟩
  rintro ⟨n,hn',he'⟩
  rw [he']
  exact hM n (h₂ n hn' he')

theorem transfer {g : ℝ → ℝ} (he : g =ᶠ[𝓝[>] t] h.winningValue) : h.Corners g := by
  filter_upwards [h.description,open_right he] with z hz heq
  have hl : g =ᶠ[𝓝 z] h.winningValue := heq
  exact ⟨hz.1.congr hl.symm,(not_congr hl.differentiableAt_iff).trans hz.2⟩

theorem band_description (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (he : NoFixed P K J t) :
    h.Corners (fun z => sInf (scores P K J z)) :=
  h.transfer (h.band_value hk hj he)

theorem global_description (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    h.Corners (optimum P K) :=
  h.transfer (h.global_value hk he hr)

end Switches

end Patterns.Weighted.CriticalOrder
