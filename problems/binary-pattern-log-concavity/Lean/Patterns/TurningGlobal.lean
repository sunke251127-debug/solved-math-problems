import Patterns.TurningSeparation
import Patterns.TurningValue

/-!
# The global value under escape and finite coverage

A finite cover is only required to match or improve each failure.
It identifies the global value and all optimizers among the target
columns. It need not include other columns tied at the same value.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Low Filter Topology Set

variable {P K N n : ℕ} {c e : Center} {t a d z : ℝ} {v w : ℕ → ℝ}

def optimum (P K : ℕ) (z : ℝ) := sInf (values P K z)

theorem Target.resize (h : Target P K c) (n : ℕ) (hn : 1 ≤ n) :
    Target P K (Joint.resize c n hn) := ⟨h.base,h.start,h.length,h.score⟩

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem hp : 1 ≤ P := h.target.length ▸ c.hp

theorem member (hz : z ∈ Icc t (t+d)) (hn : N ≤ n) :
    trial c z n ∈ values P K z :=
  ⟨resize c n (h.start.trans_le hn),h.target.fits,(h.identities _ hz n hn).support,rfl⟩

theorem least (hz : z ∈ Ioc t (t+d)) (hn : Minimum c N z n)
    (hr : ∀ e, fails P K e z → ∃ m ≥ N, trial c z m ≤ e.gap z) :
    IsLeast (values P K z) (trial c z n) := by
  refine ⟨h.member (Ioc_subset_Icc_self hz) hn.1,?_⟩
  rintro _ ⟨e,he,hi,rfl⟩
  by_contra! hl
  obtain ⟨m,hm,hg⟩ := hr e ⟨he,hi,hl.trans (h.below hz hn)⟩
  exact hl.not_ge ((hn.2 m hm).trans hg)

theorem target_optimizers (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    ∀ᶠ z in 𝓝[>] t, ∀ e, Target P K e → (optimizer P K e z ↔ Minimum c N z e.n) := by
  have ht := root_ge_one h.hp hk h.root_pos h.root
  filter_upwards [within h.width t,he.optimizers N,
    reduction h.hp hk ht he hr h.target N] with z hz hN hr'
  have hc := Ioc_subset_Icc_self hz
  intro e h'
  obtain ⟨hi,hg⟩ := h.target.equal h' (h.root_pos.trans hz.1).le e.hn
  change counts c z e.n c.k = e.row z e.k at hi
  change trial c z e.n = e.gap z at hg
  constructor
  · rintro ⟨hf,hi',ho⟩
    refine ⟨(hN e hf hi' ho).le,fun m hm => ?_⟩
    rw [hg]
    exact ho.2 (h.member hc hm)
  intro hn
  refine ⟨h'.fits,hi ▸ (h.identities z hc e.n hn.1).support,?_⟩
  rw [← hg]
  exact h.least hz hn hr'

theorem global_least (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    ∀ᶠ z in 𝓝[>] t, IsLeast (values P K z) (bestValue c N w z) := by
  have ht := root_ge_one h.hp hk h.root_pos h.root
  filter_upwards [within h.width t,reduction h.hp hk ht he hr h.target N] with z hz hr'
  exact h.least hz (h.minimum (Ioc_subset_Icc_self hz) (h.nextCuts.best hz.1)) hr'

theorem global_value (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    optimum P K =ᶠ[𝓝[>] t] bestValue c N w :=
  (h.global_least hk he hr).mono fun _ hz => hz.csInf_eq

theorem global_rate (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    Tendsto (fun z => (optimum P K z-reference P K z)/(z-t)^2)
      (𝓝[>] t) (𝓝 (-(a^2)/(4*second (quotient c) t))) := by
  apply h.value.congr'
  filter_upwards [h.global_value hk he hr] with z hz
  rw [hz]

end Ladder
end Patterns.Weighted.Turning
