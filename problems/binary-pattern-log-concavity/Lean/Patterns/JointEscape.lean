import Patterns.JointBound
import Patterns.AxisFailure

/-!
# Escape of the first failing length

At a positive first-order root, all larger activities fail. When
the root is valid, the first failing length diverges from the right
exactly when no finite equality gives strict failures arbitrarily
close on that side. This criterion has no global reduction hypothesis.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Filter Topology

def fails (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  c.fits P K ∧ 0 < c.row z c.k ∧ c.gap z < reference P K z

def contact (P K : ℕ) (c : Center) (t : ℝ) : Prop :=
  c.fits P K ∧ 0 < c.row t c.k ∧ c.gap t = reference P K t

def escapes (P K : ℕ) (t : ℝ) : Prop :=
  ∀ N : ℕ, ∀ᶠ z in 𝓝[>] t, (∃ c, fails P K c z) ∧
    ∀ c, fails P K c z → N < c.n

variable {P K N : ℕ} {t z : ℝ} {c : Center}

theorem safe_box (hp : 1 ≤ P) (hk : 1 ≤ K) (h : ∀ c ∈ box P K N, ¬fails P K c z) :
    ∀ c, fails P K c z → N < c.n := by
  intro d hd
  by_contra! hn
  exact h d (bounded_test d hp hk hd.1 hn hd.2.1 hd.2.2.le) hd

theorem contact_of_frequent (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (hf : ∃ᶠ z in 𝓝[>] t, fails P K c z) :
    contact P K c t := by
  obtain ⟨z,hz,hzt⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
  have hz' : 0 ≤ z := (ht.trans hzt).le
  have hi := (c.row_transfer c.k hz' ht).2 hz.2.1
  have h := (valid_iff hp hk ht.le).mp hv c hz.1 hi
  refine ⟨hz.1,hi,(h.eq_of_not_lt ?_).symm⟩
  intro hg
  have hl := (reference_continuousAt P K ht.le).eventually_lt (c.gap_continuousAt hi) hg
  obtain ⟨w,hw,hw'⟩ := (hf.and_eventually (hl.filter_mono nhdsWithin_le_nhds)).exists
  exact hw.2.2.asymm hw'

theorem all_above (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hz : t < z) :
    ∃ c, fails P K c z := by
  have hh := valid_subset_cap hp hk
  rw [cap_eq hp hk ht he] at hh
  exact (failure_iff hp hk (ht.trans hz).le).mp fun h => hz.not_ge (hh h).2

theorem escape_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hv : t ∈ valid P K) :
    escapes P K t ↔
      ¬∃ c, contact P K c t ∧ ∃ᶠ z in 𝓝[>] t, fails P K c z := by
  constructor
  · rintro h ⟨d,_,hd⟩
    obtain ⟨z,hz,hz'⟩ := (hd.and_eventually (h d.n)).exists
    exact (lt_irrefl _ (hz'.2 d hz))
  intro h N
  have hs : ∀ᶠ z in 𝓝[>] t, ∀ c ∈ box P K N, ¬fails P K c z := by
    apply (eventually_all_finite (box_finite P K N)).mpr
    intro d _
    by_contra hf
    exact h ⟨d,contact_of_frequent hp hk ht hv hf,hf⟩
  filter_upwards [hs,self_mem_nhdsWithin] with z hz hzt
  exact ⟨all_above hp hk ht he hzt,safe_box hp hk hz⟩

theorem escape_strict (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hs : ∀ c : Center, c.fits P K → 0 < c.row t c.k → reference P K t < c.gap t) :
    escapes P K t := by
  have hv := (valid_iff hp hk ht.le).mpr (fun c hc hi => (hs c hc hi).le)
  rw [escape_iff hp hk ht he hv]
  rintro ⟨d,⟨hd,hi,hg⟩,_⟩
  exact (hs d hd hi).ne' hg

/-- Any finite optimizer must also escape. This implication does not
require the infimum to be attained at every activity. -/
theorem escapes.optimizers (h : escapes P K t) (N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ c : Center, c.fits P K → 0 < c.row z c.k →
      IsLeast (values P K z) (c.gap z) → N < c.n := by
  filter_upwards [h N] with z hz
  intro d hd hi hg
  obtain ⟨c,hc,hi',hq⟩ := hz.1
  exact hz.2 d ⟨hd,hi,lt_of_le_of_lt (hg.2 ⟨c,hc,hi',rfl⟩) hq⟩

end Patterns.Weighted.Joint
