import Patterns.CriticalOrderValue
import Patterns.TurningGlobal

/-!
# Winning lengths in the original weight

All comparisons hold on one right interval. Its description via
the positive root includes the endpoints of every switching cell.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology Set

namespace Switches

variable {P K m n : ℕ} {c : Center} {t z : ℝ} (h : Switches P K c t)

def Near (z : ℝ) := parameter t h.e z ∈ Ioc 0 h.d ∧ t < z

def Chosen (z : ℝ) (n : ℕ) :=
  n = h.bestLengthAt z ∨ n = h.bestLengthAt z + 1 ∧ z = h.swapWeight (h.bestLengthAt z)

theorem right : ∀ᶠ z in 𝓝[>] t, h.Near z := h.reach

theorem live (hz : h.Near z) (hn : h.N ≤ n) : 0 < counts c z n c.k := by
  have hi := h.support _ (Ioc_subset_Icc_self hz.1) n hn
  rwa [weight_eq h.order_pos hz.2.le] at hi

theorem failure_iff (hz : h.Near z) (hn : h.N ≤ n) :
    trial c z n < reference P K z ↔ h.firstLengthAt z ≤ n := by
  have hi := h.failure hz.1 hn
  rw [weight_eq h.order_pos hz.2.le] at hi
  exact hi

theorem first_large (hz : h.Near z) : h.N ≤ h.firstLengthAt z :=
  (h.hit hz.1.1).large

theorem minimizes (hz : h.Near z) : Minimum c h.N z (h.bestLengthAt z) := by
  have hi := h.best hz.1
  rw [weight_eq h.order_pos hz.2.le] at hi
  exact hi

theorem improvement (hz : h.Near z) : h.winningValue z < reference P K z := by
  have hf := h.first_large hz
  exact ((h.minimizes hz).2 _ hf).trans_lt ((h.failure_iff hz hf).mpr le_rfl)

theorem choices (hz : h.Near z) :
    Minimum c h.N z n ↔ h.Chosen z n := by
  have ht := h.turn hz.1.1
  have hh := h.minima (m:=n) (Ioc_subset_Icc_self hz.1) ht
  rw [weight_eq h.order_pos hz.2.le] at hh
  rw [hh,Chosen,bestLengthAt,swapWeight]
  refine or_congr_right (and_congr_right fun _ => ?_)
  constructor
  · intro hi
    rw [← hi,weight_eq h.order_pos hz.2.le]
  intro hi
  exact (congrArg (parameter t h.e) hi).trans
    (parameter_eq t h.order_pos (h.inside ht.large).1.le)

theorem swap_limit : Tendsto h.swapWeight atTop (𝓝[>] t) := by
  have ht : Tendsto h.w atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.nextCuts.limit,
      (eventually_ge_atTop h.N).mono fun _ hn => (h.inside hn).1⟩
  exact (weight_right t h.order_pos).comp ht

theorem swap_anti (hn : h.N ≤ n) (hm : n < m) : h.swapWeight m < h.swapWeight n :=
  (weight_strict t h.order_pos (h.inside (hn.trans hm.le)).1.le (h.inside hn).1.le).mpr
    (h.nextCuts.anti n hn m hm)

theorem swap_above (hn : h.N ≤ n) : t < h.swapWeight n :=
  lt_add_of_pos_right _ (pow_pos (h.inside hn).1 h.e)

theorem at_swap (hn : h.N ≤ n) (hz : h.Near (h.swapWeight n)) :
    h.Chosen (h.swapWeight n) m ↔ m = n ∨ m = n+1 :=
  (h.choices hz).symm.trans (h.tie hn)

theorem between (hn : h.N ≤ n) (hz : h.Near z)
    (hi : z ∈ Ioo (h.swapWeight (n+1)) (h.swapWeight n)) :
    h.Chosen z m ↔ m = n+1 := by
  have hp : parameter t h.e z ∈ Ioo (h.w (n+1)) (h.w n) := by
    constructor
    · apply (weight_strict t h.order_pos
        (h.inside (hn.trans (Nat.le_succ _))).1.le hz.1.1.le).mp
      rw [weight_eq h.order_pos hz.2.le]
      exact hi.1
    apply (weight_strict t h.order_pos hz.1.1.le (h.inside hn).1.le).mp
    rw [weight_eq h.order_pos hz.2.le]
    exact hi.2
  have hh := h.solo (m:=m) hn hp
  rw [weight_eq h.order_pos hz.2.le] at hh
  exact (h.choices hz).symm.trans hh

end Switches

end Patterns.Weighted.CriticalOrder
