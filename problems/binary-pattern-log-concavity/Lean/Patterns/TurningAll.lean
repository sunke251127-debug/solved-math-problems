import Patterns.TurningGlobal
import Patterns.TurningColumns
import Patterns.JointFirst

/-!
# Exact global lengths with explicit bounds on column selection

Bounding all winning columns is enough for a complete description
of optimizers when there is a cover. Bounding every failing column
also determines the shortest failure and all later failures.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Filter Topology Set

variable {P K N : ℕ} {c : Center} {t a d : ℝ} {v w : ℕ → ℝ}

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem all_optimizers (hk : 1 ≤ K) (he : escapes P K t)
    (hr : RightCover P K t) (hb : BoundedWinners P K t) :
    ∀ᶠ z in 𝓝[>] t, ∀ e, optimizer P K e z ↔ Target P K e ∧
      (e.n = bestLength N w z ∨ e.n = bestLength N w z + 1 ∧ z = w (bestLength N w z)) := by
  have ht := root_ge_one h.hp hk h.root_pos h.root
  filter_upwards [h.target_optimizers hk he hr,hb.all h.hp hk ht he,within h.width t]
    with z hz hb' hm e
  have hh := h.all_minima (m:=e.n) (Ioc_subset_Icc_self hm) (h.nextCuts.best hm.1)
  constructor
  · intro ho
    have ht' := hb' e ho
    exact ⟨ht',hh.mp ((hz e ht').mp ho)⟩
  rintro ⟨he,hg⟩
  exact (hz e he).mpr (hh.mpr hg)

theorem all_failures (hk : 1 ≤ K) (he : escapes P K t) (hb : Bounded P K t) :
    ∀ᶠ z in 𝓝[>] t, ∀ e, fails P K e z ↔
      Target P K e ∧ firstLength N v z ≤ e.n := by
  have ht := root_ge_one h.hp hk h.root_pos h.root
  filter_upwards [hb.all h.hp hk ht he N,within h.width t] with z h' hz e
  have hu := Ioc_subset_Icc_self hz
  have hf := h.firstCuts.first hz.1
  have hp := (h.root_pos.trans hz.1).le
  constructor
  · intro hx
    obtain ⟨he,hn⟩ := h' e hx
    have hg : trial c z e.n = e.gap z := (h.target.equal he hp e.hn).2
    exact ⟨he,(h.failure_iff hu hf hn).mp (hg.trans_lt hx.2.2)⟩
  rintro ⟨he,hn⟩
  have hn' := hf.large.trans hn
  obtain ⟨hi,hg⟩ := h.target.equal he hp e.hn
  exact ⟨he.fits,(h.identities _ hu _ hn').support.trans_eq hi,
    hg.symm.trans_lt ((h.failure_iff hu hf hn').mpr hn)⟩

theorem shortest (hk : 1 ≤ K) (he : escapes P K t) (hb : Bounded P K t) :
    ∀ᶠ z in 𝓝[>] t, ∀ e, firstFails P K e z ↔
      Target P K e ∧ e.n = firstLength N v z := by
  filter_upwards [h.all_failures hk he hb,self_mem_nhdsWithin] with z hz hzt e
  have hn : 1 ≤ firstLength N v z := h.start.trans_le (h.firstCuts.first hzt).large
  constructor
  · rintro ⟨hf,hm⟩
    obtain ⟨ht,hl⟩ := (hz e).mp hf
    have hex := h.target.resize (firstLength N v z) hn
    exact ⟨ht,(hm _ ((hz _).mpr ⟨hex,le_rfl⟩)).antisymm hl⟩
  rintro ⟨ht,hl⟩
  exact ⟨(hz e).mpr ⟨ht,hl.ge⟩,fun f hf => hl.trans_le ((hz f).mp hf).2⟩

theorem ties (hk : 1 ≤ K) (he : escapes P K t)
    (hr : RightCover P K t) (hb : BoundedWinners P K t) :
    ∀ᶠ n in atTop, ∀ e, optimizer P K e (w n) ↔ Target P K e ∧ (e.n = n ∨ e.n = n+1) := by
  have hw : Tendsto w atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.nextCuts.limit,
      (eventually_ge_atTop N).mono fun n hn => (h.nextCuts.inside n hn).1⟩
  filter_upwards [hw.eventually (h.all_optimizers hk he hr hb),eventually_ge_atTop N]
    with n ho hn e
  have ht := (h.nextCuts.best (h.nextCuts.inside n hn).1).unique (h.nextCuts.tie hn)
  simpa only [ht,and_true] using ho e

theorem cells (hk : 1 ≤ K) (he : escapes P K t)
    (hr : RightCover P K t) (hb : BoundedWinners P K t) :
    ∀ᶠ n in atTop, ∀ z ∈ Ioo (w (n+1)) (w n), ∀ e,
      optimizer P K e z ↔ Target P K e ∧ e.n = n+1 := by
  obtain ⟨y,hy,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.all_optimizers hk he hr hb)
  filter_upwards [h.nextCuts.limit.eventually_lt_const hy,eventually_ge_atTop N]
    with n hy' hn z hz e
  have ht := (h.nextCuts.inside _ (hn.trans (Nat.le_succ n))).1.trans hz.1
  have hw := (h.nextCuts.best ht).unique (h.nextCuts.between hn (Ioo_subset_Ico_self hz))
  have hh : z ∈ Ioo t y := ⟨ht,hz.2.trans hy'⟩
  simpa only [hw,hz.1.ne',and_false,or_false] using hu hh e

end Ladder
end Patterns.Weighted.Turning
