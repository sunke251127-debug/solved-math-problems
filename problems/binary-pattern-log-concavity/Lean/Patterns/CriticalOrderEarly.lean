import Patterns.CriticalOrderAttained
import Patterns.CriticalOrderFamily

/-!
# The fixed early exceptions at an arbitrary valid root

Even when some fixed centers fail immediately to the right, there
are only finitely many of them in a fixed score band. They all occur
in the integer search at the single root weight. No assumption on
the slopes of the contacts is needed.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

def early (P K J : ℕ) (t : ℝ) : Set Center :=
  {d | d.k ≤ J ∧ ∀ᶠ z in 𝓝[>] t, fails P K d z}

variable {P K J N : ℕ} {t : ℝ} {c : Center}

theorem early_empty (ht : 0 ≤ t) : early P K J t = ∅ ↔ NoFixed P K J t := by
  constructor
  · intro he d hd
    have h : ¬∀ᶠ z in 𝓝[>] t, fails P K d z := by
      intro hh
      have hm : d ∈ early P K J t := ⟨hd,hh⟩
      simp [he] at hm
    exact ((fails_pieces P K d).right ht).resolve_left h
  intro h
  apply eq_empty_of_forall_notMem
  rintro d ⟨hd,hf⟩
  obtain ⟨_,hz,hz'⟩ := (hf.and (h d hd)).exists
  exact hz' hz

theorem early_table (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (ht : 0 < t)
    (hv : t ∈ LongPattern.window P K J) :
    early P K J t ⊆ ↑(IntegerSearch.search P K J t t) := by
  rintro d ⟨hd,hf⟩
  obtain ⟨hc,hs,hg⟩ := band_contact hp hk hj ht hv hd hf.frequently
  exact IntegerSearch.preserve hp hk ht.le le_rfl le_rfl hv.2.1 ⟨hc,hd,hs,hg⟩

theorem early_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (ht : 0 < t)
    (hv : t ∈ LongPattern.window P K J) : (early P K J t).Finite :=
  (Finset.finite_toSet _).subset (early_table hp hk hj ht hv)

theorem early_short (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t) (J N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ d : Center, d.k ≤ J → fails P K d z → d.n ≤ N → d ∈ early P K J t := by
  have hu : ∀ᶠ z in 𝓝[>] t, ∀ d ∈ list P K J N, fails P K d z → d ∈ early P K J t := by
    apply (eventually_all_finite (list_finite P K J N)).mpr
    intro d hd
    rcases (fails_pieces P K d).right ht with hf|hf
    · exact Eventually.of_forall fun _ _ => ⟨hd.2,hf⟩
    exact hf.mono fun _ hh h => (hh h).elim
  filter_upwards [hu] with z hz d hi hf hn
  exact hz d ⟨bounded_test d hp hk hf.1 hn hf.2.1 hf.2.2.le,hi⟩ hf

/-- The two groups are separated in word length. -/
structure Split (h : Switches P K c t) (J : ℕ) (z : ℝ) : Prop where
  near : h.Near z
  inc : firstOddAtLeast K ≤ J
  short : ∀ d ∈ early P K J t, d.n < h.firstLengthAt z
  failures : ∀ d : Center, d.k ≤ J ∧ fails P K d z ↔
    d ∈ early P K J t ∨ Target P K d ∧ h.firstLengthAt z ≤ d.n

namespace Switches

variable (h : Switches P K c t)

theorem split (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hv : t ∈ LongPattern.window P K J) :
    ∀ᶠ z in 𝓝[>] t, Split h J z := by
  have ht := root_ge_one h.hp hk h.root_pos h.root
  have hs := early_finite h.hp hk hj h.root_pos hv
  have he : ∀ᶠ z in 𝓝[>] t, ∀ d ∈ early P K J t, fails P K d z ∧ d.n < h.firstLengthAt z :=
    (eventually_all_finite hs).mpr fun d hd =>
      hd.2.and (h.first_grows.eventually (eventually_gt_atTop d.n))
  obtain ⟨M,hM⟩ := long_failures h.hp hk ht J
  filter_upwards [h.right,he,hM,early_short h.hp hk h.root_pos.le J (max M h.N)]
    with z hz hh hm hu
  have hz' := (h.root_pos.trans hz.2).le
  refine ⟨hz,hj,fun d hd => (hh d hd).2,fun d => ?_⟩
  constructor
  · rintro ⟨hi,hf⟩
    rcases le_or_gt d.n (max M h.N) with hn|hn
    · exact .inl (hu d hi hf hn)
    have hd := hm d hi hf ((le_max_left _ _).trans hn.le)
    have hg : trial c z d.n = d.gap z := (h.target.equal hd hz' d.hn).2
    exact .inr ⟨hd,(h.failure_iff hz ((le_max_right _ _).trans hn.le)).mp (hg.trans_lt hf.2.2)⟩
  rintro (hd|⟨hd,hn⟩)
  · exact ⟨hd.1,(hh d hd).1⟩
  have hn' := (h.first_large hz).trans hn
  obtain ⟨hs',hg⟩ := h.target.equal hd hz' d.hn
  exact ⟨hd.score.trans_le hj,hd.fits,(h.live hz hn').trans_eq hs',
    hg.symm.trans_lt ((h.failure_iff hz hn').mpr hn)⟩

end Switches

end Patterns.Weighted.CriticalOrder
