import Patterns.CriticalOrderCounts
import Patterns.CriticalOrderLocal

/-!
Check the three different questions at a critical root. The criteria
for the minimum do not assume that the first failure escapes.
No example assumes existence of a degenerate root in the word model.
-/

open Patterns Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.Turning Patterns.Weighted.LongPattern
open Patterns.Weighted.CriticalOrder
open Filter Topology Set

variable {P K J : ℕ} {t z : ℝ} {c : Center}

example (ht : 0 ≤ t) (ha : ∀ᶠ z in 𝓝[>] t, ∃ c, optimizer P K c z) :
    FiniteFormulas P K t ↔ ∃ c, ∀ᶠ z in 𝓝[>] t, optimizer P K c z :=
  global_formulas ht ha

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : Target P K c) (ht : 0 < t)
    (hr : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : LocalAxis.ColumnPass P K c t) :
    ∃ e b, Leading t b e (quotient c) ∧ 0 < e ∧ e+1 ≤ 2*(c.k+1) ∧ 0 < b ∧
      (e = 1 ↔ second (quotient c) t ≠ 0) :=
  positive_order hp hk hc ht hr hv

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (ht : 0 < t) :
    NoFixed P K J t ↔
      ∀ d ∈ IntegerSearch.search P K J t t, 0 < d.row t d.k →
        reference P K t ≤ d.gap t ∧
        (d.gap t = reference P K t → ∀ᶠ z in 𝓝[>] t, ¬fails P K d z) :=
  search_iff hp hk hj ht

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (ht : 0 < t) :
    OnFilter (scores P K J) (𝓝[<] t) := band_left hp hk hj ht

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 ≤ t) (hc : Target P K c) :
    ¬Formulas (scores P K J) t ↔ t ∈ LongPattern.window P K J ∧
      ∃ h : Switches P K c t, ∃ᶠ z in 𝓝[>] t,
        ∀ d ∈ early P K J t, h.winningValue z < d.gap z :=
  band_switching_iff hp hk hj ht hc

example (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t)
    (hc : Target P K c) (hr : RightCover P K t) :
    ¬FiniteFormulas P K t ↔ t ∈ valid P K ∧ ∃ h : Switches P K c t,
      ∀ d, contact P K d t → ∃ᶠ z in 𝓝[>] t, h.winningValue z < d.gap z :=
  global_switching_iff hp hk ht hc hr

variable (h : Switches P K c t)

example (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hv : t ∈ LongPattern.window P K J) :
    ∀ᶠ z in 𝓝[>] t, ∀ d : Center, d.k ≤ J ∧ fails P K d z ↔
      d ∈ early P K J t ∨ Target P K d ∧ h.firstLengthAt z ≤ d.n :=
  (h.split hk hj hv).mono fun _ r => r.failures

example (r : Split h J z) (d : Center) :
    bandBest P K J d z ↔ (d ∈ early P K J t ∨ Target P K d ∧ h.Chosen z d.n) ∧
      IsLeast (CriticalOrder.candidates h J z) (d.gap z) := r.winners d

example (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (he : NoFixed P K J t) :
    ∀ᶠ n in atTop, ∀ d, bandBest P K J d (h.swapWeight n) ↔
      Target P K d ∧ (d.n = n ∨ d.n = n+1) :=
  h.ties (h.band hk hj he)

example (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (he : NoFixed P K J t) :
    ∀ᶠ M in atTop, ∀ z > t,
      (cornersIn (fun x => sInf (scores P K J x)) z (h.swapWeight M)).Finite ∧
      (cornersIn (fun x => sInf (scores P K J x)) z (h.swapWeight M)).ncard =
        h.bestLengthAt z - M :=
  h.count (h.band_description hk hj he)

example (hne : second (quotient c) t ≠ 0) :
    Tendsto (fun z => (h.bestLengthAt z:ℝ)/h.firstLengthAt z) (𝓝[>] t) (𝓝 2) :=
  h.usual hne

example (hk : 1 ≤ K) (he : escapes P K t) (hr : RightCover P K t) :
    Tendsto (fun z => (optimum P K z-reference P K z)/(parameter t h.e z)^(h.e+1))
      (𝓝[>] t) (𝓝 (-h.loss)) := h.global_rate hk he hr

example (hk : 1 ≤ K) (he : escapes P K t) (hb : Turning.Bounded P K t)
    {d f : ℝ → Center} (hd : ∀ᶠ z in 𝓝[>] t, optimizer P K (d z) z)
    (hf : ∀ᶠ z in 𝓝[>] t, firstFails P K (f z) z) :
    Tendsto (fun z => ((d z).n:ℝ)/(f z).n) (𝓝[>] t) (𝓝 (radical h.e ((h.e:ℝ)+1))) :=
  h.global_ratio hk he hb hd hf
