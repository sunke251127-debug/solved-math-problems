import Patterns.AxisPressureAll

/-! The density tests use all scores. There is no numerical cutoff. -/

open Patterns Patterns.Weighted Patterns.Weighted.Axis
  Patterns.Weighted.AxisPressure Patterns.Weighted.LocalAxis Filter Set Topology

variable {P K p : ℕ} {z D x : ℝ}

example (hp : 1 ≤ P) (hz : 0 < z) (h : z ∈ valid P K) :
    reference P K z ≤ bulk P z :=
  valid_bound hp hz h

example (hp : 1 ≤ P) (hz : 0 < z) (h : z ∈ valid P K)
    (hl : P ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    reference P K z ≤ Density.profile p x z :=
  valid_profile hp hz h hl hx

example (hp : 1 ≤ P) (hz : 0 < z) (h : bulk P z < reference P K z) (J : ℕ) :
    ∃ c : Center, c.fits P K ∧ J < c.k ∧ 0 < c.row z c.k ∧ c.gap z < reference P K z := by
  obtain ⟨c,_,_,_,hc,hk,_,hi,hg⟩ := high_failure hp hz h J
  exact ⟨c,hc,hk,hi,hg⟩

example (hp : 2 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) (hz : 0 < z)
    (h : Density.profile p x z < D) (N : ℕ) :
    ∃ c : Center, c.p = p ∧ N < c.k ∧ N < c.n ∧ 0 < c.row z c.k ∧ c.gap z < D := by
  obtain ⟨c,_,_,ha,hb,hk,hn,hi,hg⟩ := AxisPressure.witness hp hx hz h N
  exact ⟨c,by simp [Center.p,ha,hb],hk,by omega,hi,hg⟩

example {Z : ℝ} (m : Model Z) (hp : 2 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) (hz : 0 < m.z) :
    Tendsto (AxisPressure.score m p x) atTop (𝓝 (1 / AxisPressure.speed p m.z x)) :=
  score_limit m hp hx.1 hx.2 hz

example (hp : 55 ≤ p) (hz : 2000*(p:ℝ)^2 ≤ z) :
    ∃ y ∈ Ioo (0:ℝ) 1, Density.profile p y z < 23/25 := trial_profile hp hz

example (hp : 1 ≤ P) (hz : 2000*((max P 55:ℕ):ℝ)^2 ≤ z) (h : z ∈ valid P K) :
    1/4 < AxisBand.drop P (firstOddAtLeast K) z := large_drop hp hz h

example (hp : 55 ≤ P) (hk : 278 ≤ K)
    (hl : 506*(P:ℝ)^2 ≤ z) (hu : z ≤ 756*(P:ℝ)^2) (N : ℕ) :
    ∃ c : Center, c.fits P K ∧ c.p = P ∧ N < c.k ∧
      0 < c.row z c.k ∧ c.gap z < reference P K z :=
  excluded_strip hp hk hl hu N

example (hp : 55 ≤ P) (hk : 278 ≤ K) (hz : 0 < z) (h : z ∈ valid P K) :
    ¬AxisBand.Middle P K z := no_middle hp hk hz h

example (hp : 55 ≤ P) (hk : 278 ≤ K) (h : ¬AtMostTwo (valid P K)) :
    ∃ b ∈ valid P K, ∃ d ∈ valid P K, 1 < b ∧ b < d ∧
      ((b/(P:ℝ)^2 < 506 ∧ ∀ᶠ J in atTop, AxisBand.Slow P K J b) ∨
       (756 < b/(P:ℝ)^2 ∧ ∀ᶠ J in atTop, AxisBand.Fast P K J b d)) :=
  AxisPressure.remaining hp hk h

example (hz : 506*55^2 ≤ z) (hu : z ≤ 756*55^2) (N : ℕ) :
    ∃ c : Center, c.fits 1 45000 ∧ c.p = 55 ∧ N < c.k ∧
      0 < c.row z c.k ∧ c.gap z < reference 1 45000 z := by
  have h : High 1 45000 := ⟨by decide,Or.inr (by decide)⟩
  exact full_strip le_rfl h (by simpa using hz) (by simpa using hu) N

example {c : Center} (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (hs : 124 ≤ c.k) (hg : 0 ≤ c.gap z) (he : c.gap z = reference P K z) :
    z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36 :=
  positive_limit hp hk hc hz hs he.le hg

example (hp : 55 ≤ P) (hk : 278 ≤ K) (h : ¬AtMostTwo (valid P K)) :
    ∃ d ∈ valid P K, AxisPressure.Test P K d :=
  high_long hp hk h
