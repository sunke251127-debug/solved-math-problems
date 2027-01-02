import Patterns.TurningAlgebraic
import Patterns.TurningCertified
import Patterns.TurningAll
import Patterns.TurningCount
import Patterns.TurningSharp

/-! The single-column theorem, its limiting constants, and the two levels of coverage. -/

open Patterns Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.Turning Filter Topology Set

-- Count original cutoffs and distinguish the last positive and negative signs.
example : certifiedPairs.Nodup ∧ certifiedPairs.length = 486 := certified_count

example : (2,57) ∈ certifiedPairs ∧ (2,58) ∉ certifiedPairs ∧
    (3,688) ∈ certifiedPairs ∧ (3,691) ∉ certifiedPairs := by
  simp only [certified_iff,Second.positiveCases,firstOddAtLeast]
  decide

-- A concrete high score, with no assumptions about the other columns.
example : ∃ t : ℝ, 0 < t ∧ firstCoeff 3 689 t = 0 ∧
    ∃ c a d N v w, Ladder 3 688 c t a d N v w ∧
      Tendsto (fun z => (bestLength N w z:ℝ) / firstLength N v z) (𝓝[>] t) (𝓝 2) ∧
      ∀ n ≥ N, IsAlgebraic ℚ (w n) ∧ (minpoly ℚ (w n)).natDegree ≤ 1378 := by
  have hh : (3,688) ∈ certifiedPairs := (certified_iff _ _).mpr (.inr (.inr (by decide)))
  obtain ⟨t,⟨ht,he,⟨c,hc⟩,hl⟩,_⟩ := certified_switches hh
  obtain ⟨a,d,N,v,w,h⟩ := hl c hc
  refine ⟨t,ht,he,c,a,d,N,v,w,h,h.ratio,?_⟩
  intro n hn
  have hk : c.k = 689 := hc.score
  simpa only [hk] using h.next_degree hn

variable {P K N : ℕ} {c : Center} {t a d : ℝ} {v w : ℕ → ℝ}
  (h : Ladder P K c t a d N v w)
include h

example {n : ℕ} (hn : N ≤ n) :
    v n < w n ∧ ∀ m, Minimum c N (w n) m ↔ m = n ∨ m = n+1 :=
  h.shared hn

example {n : ℕ} (hn : N ≤ n) :
    trial c (v n) n = reference P K (v n) ∧
    ∀ m ≥ N, trial c (v n) m < reference P K (v n) ↔ n < m := by
  have hz := Ioo_subset_Icc_self (h.firstCuts.inside n hn)
  exact ⟨(h.first _ hz n hn).eq.mpr rfl,fun _ hm =>
    h.failure_iff hz (h.firstCuts.hit_at hn) hm⟩

example : ∃ q, Sharp t (2 * second (quotient c) t / a) q (bestLength N w) := by
  obtain ⟨q,_,hq⟩ := h.next_phase
  exact ⟨q,hq⟩

example : ∀ᶠ M in atTop, ∀ z > t,
    (cornersIn (bestValue c N w) z (w M)).ncard = bestLength N w z - M :=
  h.count.mono fun _ hm z hz => (hm z hz).2

-- Only the value and its derivative jumps use this weaker coverage.
example (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    Tendsto (fun z => (optimum P K z-reference P K z)/(z-t)^2) (𝓝[>] t)
      (𝓝 (-(a^2)/(4*second (quotient c) t))) ∧
    ∀ᶠ n in atTop, ¬DifferentiableAt ℝ (optimum P K) (w n) :=
  ⟨h.global_rate hk he hr,h.global_corners hk he hr⟩

-- Bounding all failures both gives coverage and excludes other winners.
example (hk : 1 ≤ K) (he : escapes P K t) (hb : Turning.Bounded P K t) :
    (∀ᶠ z in 𝓝[>] t, ∀ e, firstFails P K e z ↔ Target P K e ∧ e.n = firstLength N v z) ∧
    ∀ᶠ n in atTop, ∀ e, optimizer P K e (w n) ↔ Target P K e ∧ (e.n = n ∨ e.n = n+1) :=
  ⟨h.shortest hk he hb,h.ties hk he hb.cover (hb.winners he)⟩
