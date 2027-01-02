import Patterns.ScoreThreeLimit

/-!
# Locating both finite endpoints for scores through three

These intervals are in the original activity, not scaled by P².
The conclusions about the band are unconditional on higher scores.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis LongPattern Set

variable {P K : ℕ} {W : ℝ}

theorem small_enclosure (hw : 0 < W) (he : firstCoeff 1 3 W = 0) :
    4413436023838113248/10^18 < W ∧ W < 4413436023838113249/10^18 := by
  constructor
  · apply (coeff_sign (by decide) (by decide) hw he (by norm_num)).1.mp
    rw [first_one (by norm_num)]
    norm_num [small]
  apply (coeff_sign (by decide) (by decide) hw he (by norm_num)).2.mp
  rw [first_one (by norm_num)]
  norm_num [small]

theorem double_enclosure (hw : 0 < W) (he : firstCoeff 2 3 W = 0) :
    45695533723655195861/10^18 < W ∧ W < 45695533723655195862/10^18 := by
  constructor
  · apply (coeff_sign (by decide) (by decide) hw he (by norm_num)).1.mp
    rw [first_two (by norm_num)]
    norm_num [double]
  apply (coeff_sign (by decide) (by decide) hw he (by norm_num)).2.mp
  rw [first_two (by norm_num)]
  norm_num [double]

theorem unbounded (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 3)
    (hl : K = 1 ∨ 3 ≤ P) : window P K 3 = Ici 0 := by
  rw [exact_window hp hk hu]
  apply cap_unbounded hp hk
  rcases hl with rfl|hl
  · exact hp
  exact (first_le hk hu).trans hl

theorem bounded (hp : 1 ≤ P) (hl : P ≤ 2) (hk : K = 2 ∨ K = 3) :
    ∃! W : ℝ, 0 < W ∧ firstCoeff P 3 W = 0 ∧ window P K 3 = Icc 0 W ∧
      ∀ z : ℝ, W < z → ∃! m, ∀ n, failureAt P K n z ↔ m ≤ n := by
  have h₁ : 1 ≤ K := by omega
  have h₂ : K ≤ 3 := by omega
  have hj : firstOddAtLeast K = 3 := by rcases hk with rfl|rfl <;> decide
  obtain ⟨w,⟨hw,he⟩,hu⟩ := (root_iff hp (by decide : 1 ≤ 3)).mpr (show P < 3 by omega)
  have hr := cap_eq hp h₁ hw (by rwa [hj])
  refine ⟨w,⟨hw,he,(exact_window hp h₁ h₂).trans hr,?_⟩,fun v hv => hu v ⟨hv.1,hv.2.1⟩⟩
  intro z hz
  have ho : z ∉ cap P K := by rw [hr]; exact fun hh => hz.not_ge hh.2
  have ha : ∃ d : Track, d.base = true ∧ P = d.param := by
    interval_cases P
    · exact ⟨.desc,rfl,rfl⟩
    exact ⟨.longer,rfl,rfl⟩
  obtain ⟨d,hd,rfl⟩ := ha
  exact first_length hd hk (hw.trans hz).le ho

end Patterns.Weighted.ScoreThree
