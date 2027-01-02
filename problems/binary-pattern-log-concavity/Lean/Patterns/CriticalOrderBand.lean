import Patterns.CriticalOrderLength
import Patterns.LastShiftList
import Patterns.JointFirst

/-!
# A right-hand test using only finitely many contacts

At bounded scores the failure of any fixed center is eventually
constant as a predicate on the right. To exclude fixed failures,
it suffices to check validity at the root and every finite tie
there. A finite contact list then controls the moving tail.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

/-- No fixed center in the band keeps failing just to the right. -/
def NoFixed (P K J : ℕ) (t : ℝ) :=
  ∀ c : Center, c.k ≤ J → ∀ᶠ z in 𝓝[>] t, ¬fails P K c z

def bandFirst (P K J : ℕ) (c : Center) (z : ℝ) :=
  c.k ≤ J ∧ fails P K c z ∧ ∀ d : Center, d.k ≤ J → fails P K d z → c.n ≤ d.n

def bandBest (P K J : ℕ) (c : Center) (z : ℝ) :=
  c.k ≤ J ∧ c.fits P K ∧ 0 < c.row z c.k ∧ IsLeast (scores P K J z) (c.gap z)

variable {P K J N : ℕ} {t : ℝ} {c : Center}

theorem NoFixed.safe (h : NoFixed P K J t) (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ c : Center, c.k ≤ J → fails P K c z → N < c.n := by
  have hs : ∀ᶠ z in 𝓝[>] t, ∀ c ∈ list P K J N, ¬fails P K c z :=
    (eventually_all_finite (list_finite P K J N)).mpr fun c hc => h c hc.2
  filter_upwards [hs] with z hz c hi hc
  exact lt_of_not_ge fun hn => hz c ⟨bounded_test c hp hk hc.1 hn hc.2.1 hc.2.2.le,hi⟩ hc

theorem noFixed_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t) :
    NoFixed P K J t ↔ ¬∃ c, ∀ᶠ z in 𝓝[>] t, bandFirst P K J c z := by
  constructor
  · rintro h ⟨c,hh⟩
    obtain ⟨z,hz⟩ := hh.exists
    obtain ⟨y,hy,hd⟩ := (hh.and (h c hz.1)).exists
    exact hd hy.2.1
  intro h
  classical
  let p := fun n => ∃ c : Center, c.k ≤ J ∧ c.n = n ∧ ∀ᶠ z in 𝓝[>] t, fails P K c z
  by_cases hex : ∃ n, p n
  · obtain ⟨c,hi,hn,hf⟩ := Nat.find_spec hex
    have hs : ∀ᶠ z in 𝓝[>] t, ∀ d ∈ list P K J (c.n-1), ¬fails P K d z := by
      apply (eventually_all_finite (list_finite P K J (c.n-1))).mpr
      intro d hd
      refine ((fails_pieces P K d).right ht).resolve_left fun hx => ?_
      have hl := Nat.find_min' hex (show p d.n from ⟨d,hd.2,rfl,hx⟩)
      have := hd.1.2.1
      have := c.hn
      omega
    apply False.elim
    apply h
    refine ⟨c,?_⟩
    filter_upwards [hf,hs] with z hz hs'
    refine ⟨hi,hz,fun d hd hf => le_of_not_gt fun hl => ?_⟩
    exact hs' d ⟨bounded_test d hp hk hf.1 (by omega) hf.2.1 hf.2.2.le,hd⟩ hf
  exact fun d hd => ((fails_pieces P K d).right ht).resolve_left fun hx =>
    hex ⟨d.n,d,hd,rfl,hx⟩

theorem NoFixed.passes (h : NoFixed P K J t) (ht : 0 ≤ t)
    (hc : c.fits P K) (hi : c.k ≤ J) : LocalAxis.ColumnPass P K c t := by
  intro n hn hs
  let d := resize c n hn
  change 0 < d.row t d.k at hs
  change reference P K t ≤ d.gap t
  by_contra! hg
  have he := ((d.continuous_row _).continuousAt.eventually (lt_mem_nhds hs)).and
    ((d.gap_continuousAt hs).eventually_lt (reference_continuousAt P K ht) hg)
  obtain ⟨z,hz,hs,hg⟩ := ((h d hi).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact hz ⟨hc,hs,hg⟩

theorem NoFixed.valid (h : NoFixed P K J t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (ht : 0 ≤ t) : t ∈ LongPattern.window P K J :=
  (window_iff hp hk hj ht).mpr fun c hc hi => h.passes ht hc hi c.n c.hn

theorem NoFixed.switches (h : NoFixed P K J t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (hc : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) : Nonempty (Switches P K c t) :=
  CriticalOrder.switches hp hk hc ht he (h.passes ht.le hc.fits (hc.score.trans_le hj))

theorem of_escapes (he : escapes P K t) (J : ℕ) : NoFixed P K J t := by
  intro c _
  filter_upwards [he c.n] with z hz hc
  exact lt_irrefl _ (hz.2 c hc)

theorem every_band (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) :
    escapes P K t ↔ ∀ J ≥ firstOddAtLeast K, NoFixed P K J t := by
  refine ⟨fun h J _ => of_escapes h J,fun h => ?_⟩
  refine (root_dichotomy hp hk ht he).resolve_left ?_
  rintro ⟨d,hd⟩
  obtain ⟨z,hz,hz'⟩ := (hd.and (h (max (firstOddAtLeast K) d.k)
    (le_max_left _ _) d (le_max_right _ _))).exists
  exact hz' hz.1

end Patterns.Weighted.CriticalOrder
