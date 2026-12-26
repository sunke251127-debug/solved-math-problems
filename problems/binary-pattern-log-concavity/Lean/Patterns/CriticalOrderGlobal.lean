import Patterns.CriticalOrderCells
import Patterns.TurningColumns

/-!
# Which boundedness assumptions are needed for the full family?

On escape a finite cover is equivalent to the predicted minimum.
Bounding all ties gives exactly the list of optimizers, and bounding
all failures gives their exact list. No bound on word length is used.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

variable {P K J : ℕ} {c : Center} {t z : ℝ}

theorem AtWeight.optimizer_iff {h : Switches P K c t} (r : AtWeight h J z)
    (hl : IsLeast (values P K z) (h.winningValue z)) (d : Center) :
    d.k ≤ J ∧ optimizer P K d z ↔ Target P K d ∧ h.Chosen z d.n := by
  rw [← r.winners]
  constructor
  · rintro ⟨hi,hf,hs,ho⟩
    refine ⟨hi,hf,hs,?_⟩
    rw [ho.unique hl]
    exact r.least
  rintro ⟨hi,hf,hs,ho⟩
  refine ⟨hi,hf,hs,?_⟩
  rw [ho.unique r.least]
  exact hl

namespace Switches

variable (h : Switches P K c t)

theorem global_member (hz : h.Near z) : h.winningValue z ∈ values P K z := by
  have hn := (h.minimizes hz).1
  exact ⟨resize c (h.bestLengthAt z) (h.start.trans_le hn),h.target.fits,h.live hz hn,rfl⟩

theorem global_least (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    ∀ᶠ z in 𝓝[>] t, IsLeast (values P K z) (h.winningValue z) := by
  have ht := root_ge_one h.hp hk h.root_pos h.root
  filter_upwards [h.right,reduction h.hp hk ht he hr h.target h.N] with z hz hu
  refine ⟨h.global_member hz,?_⟩
  rintro _ ⟨d,hf,hs,rfl⟩
  by_contra! hl
  obtain ⟨n,hn,hg⟩ := hu _ ⟨hf,hs,hl.trans (h.improvement hz)⟩
  exact hl.not_ge (((h.minimizes hz).2 _ hn).trans hg)

theorem cover_iff (hk : 1 ≤ K) (he : escapes P K t) :
    RightCover P K t ↔ ∀ᶠ z in 𝓝[>] t, IsLeast (values P K z) (h.winningValue z) := by
  refine ⟨h.global_least hk he,fun hl => ?_⟩
  refine ⟨{c},finite_singleton _,fun d hd => (mem_singleton_iff.mp hd).symm ▸ h.target.fits,?_⟩
  filter_upwards [h.right,hl] with z hz hg d hd
  have hn := (h.minimizes hz).1
  exact ⟨c,mem_singleton _,h.bestLengthAt z,h.start.trans_le hn,h.live hz hn,
    hg.2 ⟨d,hd.1,hd.2.1,rfl⟩⟩

theorem global_value (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    optimum P K =ᶠ[𝓝[>] t] h.winningValue :=
  (h.global_least hk he hr).mono fun _ hl => hl.csInf_eq

theorem global_rate (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    Tendsto (fun z => (optimum P K z-reference P K z)/(parameter t h.e z)^(h.e+1))
      (𝓝[>] t) (𝓝 (-h.loss)) := by
  apply h.value_rate.congr'
  filter_upwards [h.global_value hk he hr] with z hz
  rw [hz]

theorem fixed_scores (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t)
    (hj : firstOddAtLeast K ≤ J) :
    ∀ᶠ z in 𝓝[>] t, ∀ d : Center,
      d.k ≤ J ∧ optimizer P K d z ↔ Target P K d ∧ h.Chosen z d.n := by
  filter_upwards [h.every hk he hj,h.global_least hk he hr] with z r hl
  exact r.optimizer_iff hl

theorem winners_iff (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    BoundedWinners P K t ↔ h.Identifies (optimizer P K) := by
  constructor
  · rintro ⟨B,hB⟩
    filter_upwards [hB,h.fixed_scores hk he hr (le_max_left _ B)] with z hb hl d
    rw [← hl d]
    exact ⟨fun hd => ⟨(hb d hd).2.trans (le_max_right _ _),hd⟩,And.right⟩
  intro hi
  refine ⟨max P (firstOddAtLeast K),?_⟩
  filter_upwards [hi] with z hz d hd
  have ht := ((hz d).mp hd).1
  exact ⟨ht.length.trans_le (le_max_left _ _),ht.score.trans_le (le_max_right _ _)⟩

theorem failures_iff (hk : 1 ≤ K) (he : escapes P K t) :
    Turning.Bounded P K t ↔ ∀ᶠ z in 𝓝[>] t, ∀ d, fails P K d z ↔
      Target P K d ∧ h.firstLengthAt z ≤ d.n := by
  constructor
  · rintro ⟨B,hB⟩
    filter_upwards [hB,h.every hk he (le_max_left _ B)] with z hb r d
    rw [← r.failures d]
    exact ⟨fun hd => ⟨(hb d hd).2.trans (le_max_right _ _),hd⟩,And.right⟩
  intro hi
  refine ⟨max P (firstOddAtLeast K),?_⟩
  filter_upwards [hi] with z hz d hd
  have ht := ((hz d).mp hd).1
  exact ⟨ht.length.trans_le (le_max_left _ _),ht.score.trans_le (le_max_right _ _)⟩

end Switches

end Patterns.Weighted.CriticalOrder
