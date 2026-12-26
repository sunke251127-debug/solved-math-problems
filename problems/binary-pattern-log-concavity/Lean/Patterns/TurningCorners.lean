import Patterns.TurningLocal

/-!
# Precisely the switch weights are corners on a right interval

We work on the open right side. The global conclusion needs escape
and a finite cover, with no bound on all the other tied optimizers.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Filter Topology Set

variable {P K N n : ℕ} {c : Center} {t a d z : ℝ} {v w : ℕ → ℝ}

theorem open_right {p : ℝ → Prop} (h : ∀ᶠ z in 𝓝[>] t, p z) :
    ∀ᶠ z in 𝓝[>] t, ∀ᶠ y in 𝓝 z, p y := by
  obtain ⟨x,hx,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hx] with z hz
  exact eventually_of_mem (Ioo_mem_nhds hz.1 hz.2) (fun _ hy => h' hy)

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem description :
    ∀ᶠ z in 𝓝[>] t, ContinuousAt (bestValue c N w) z ∧
      (¬DifferentiableAt ℝ (bestValue c N w) z ↔ ∃ n ≥ N, z = w n) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h.corners
  have hg : Tendsto (bestLength N w) (𝓝[>] t) atTop :=
    h.nextCuts.grows (eventually_of_mem self_mem_nhdsWithin fun _ hz =>
      (h.nextCuts.best hz).toBracket)
  filter_upwards [hg.eventually (eventually_gt_atTop (max M N)),within h.width t] with z hn hz
  obtain ⟨i,hi⟩ : ∃ i, bestLength N w z = i+1 :=
    ⟨bestLength N w z - 1,by omega⟩
  have ht := h.nextCuts.best hz.1
  rw [hi] at ht
  have hl : N ≤ i := by omega
  have h₁ := ht.strict i hl (by omega)
  have h₂ : ∀ n ≥ N, z = w n → M ≤ n := by
    intro n hn' he
    have hh := ht.unique (show Turn N w z n from he.symm ▸ h.nextCuts.tie hn')
    omega
  rcases ht.lower.eq_or_lt with he|he
  · subst z
    have hs := Ioc_subset_Icc_self hz
    have hc : ContinuousAt (fun y => min (branch c (i+1) y) (branch c (i+2) y)) (w (i+1)) :=
      (h.smooth hs (by omega : N ≤ i+1)).continuousAt.min
        (h.smooth hs (by omega : N ≤ i+2)).continuousAt
    exact ⟨hc.congr (h.pair hl).symm,fun _ => ⟨i+1,by omega,rfl⟩,
      fun _ => hM (i+1) (by omega)⟩
  have hd := h.off hl ⟨he,h₁⟩
  refine ⟨hd.continuousAt,fun hn' => (hn' hd).elim,?_⟩
  rintro ⟨n,hn',he'⟩
  rw [he']
  exact hM n (h₂ n hn' he')

theorem global_description (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    ∀ᶠ z in 𝓝[>] t, ContinuousAt (optimum P K) z ∧
      (¬DifferentiableAt ℝ (optimum P K) z ↔ ∃ n ≥ N, z = w n) := by
  filter_upwards [h.description,open_right (h.global_value hk he hr)] with z hz heq
  have hl : optimum P K =ᶠ[𝓝 z] bestValue c N w := heq
  exact ⟨hz.1.congr hl.symm,(not_congr hl.differentiableAt_iff).trans hz.2⟩

theorem global_corners (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    ∀ᶠ n in atTop, ¬DifferentiableAt ℝ (optimum P K) (w n) := by
  have hw : Tendsto w atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.nextCuts.limit,
      (eventually_ge_atTop N).mono fun n hn => (h.nextCuts.inside n hn).1⟩
  filter_upwards [hw.eventually (h.global_description hk he hr),eventually_ge_atTop N]
    with n hz hn
  exact hz.2.mpr ⟨n,hn,rfl⟩

end Ladder
end Patterns.Weighted.Turning
