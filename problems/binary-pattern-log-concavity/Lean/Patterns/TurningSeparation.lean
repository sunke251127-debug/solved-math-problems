import Patterns.TurningTarget
import Patterns.JointCover
import Patterns.JointEscape

/-!
# Escaping failures in any fixed finite list of columns

Activity and length can vary simultaneously. Every non-active
column in the list loses uniformly for sufficiently long words.
Escape excludes its remaining, finitely many lengths.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Low Filter Topology Set

variable {P K N : ℕ} {c e : Center} {t z : ℝ} {s : Set Center}

theorem Target.equal (h : Target P K c) (he : Target P K e)
    (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    counts c z n c.k = counts e z n e.k ∧ trial c z n = trial e z n := by
  have hw : counts c z n = counts e z n :=
    words_eq (c.atWeight z hz) (e.atWeight z hz) (h.base.trans he.base.symm)
      (h.start.trans he.start.symm) (h.length.trans he.length.symm) rfl n hn
  have hk := h.score.trans he.score.symm
  simp only [trial,hw,hk,and_self]

theorem root_ge_one (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) : 1 ≤ t := by
  have hh := valid_subset_cap hp hk
  rw [cap_eq hp hk ht he] at hh
  exact (hh (unit_valid hp hk ⟨zero_le_one,le_rfl⟩)).2

theorem separates (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t)
    (hc : c.fits P K) : ∀ᶠ x in around t,
    trial c x.1 x.2 < reference P K x.1 → Target P K c := by
  have ht' := zero_lt_one.trans_le ht
  rcases (reference_le hp hk ht'.le c hc).eq_or_lt with he|he
  · have h := (quotient_limit c ht'.le).symm.trans he.symm
    obtain ⟨hb,hs,hl,hk⟩ := active (c.atWeight t ht'.le) hp hk hc.1 hc.2 ht h
    exact Eventually.of_forall fun _ _ => ⟨hb,hs,hl,hk⟩
  have h₁ := (quotient c).joint (quotient_origin c ht'.le)
  have h₂ : Tendsto (fun x : ℝ × ℕ => reference P K x.1) (around t)
      (𝓝 (reference P K t)) := (reference_continuousAt P K ht'.le).tendsto.comp tendsto_fst
  filter_upwards [supported c ht',h₂.eventually_lt h₁ he] with x hx hh
  exact fun h => (h.asymm (hh.trans_eq hx.2)).elim

theorem only_target (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t) (he : escapes P K t)
    (hs : s.Finite) (hf : ∀ c ∈ s, c.fits P K) (N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ c ∈ s, ∀ n : ℕ, 1 ≤ n → 0 < counts c z n c.k →
      trial c z n < reference P K z → Target P K c ∧ N ≤ n := by
  have hh : ∀ᶠ x in around t, ∀ c ∈ s, trial c x.1 x.2 < reference P K x.1 → Target P K c :=
    (eventually_all_finite hs).mpr fun _ h => separates hp hk ht (hf _ h)
  obtain ⟨M,hM⟩ := Joint.rectangle (p:=fun z n =>
    ∀ c ∈ s, trial c z n < reference P K z → Target P K c) hh
  filter_upwards [he (max N M),hM.filter_mono nhdsWithin_le_nhds] with z hz h
  intro c hc n hn hi hg
  have hl : max N M < n := hz.2 (resize c n hn) ⟨hf c hc,hi,hg⟩
  exact ⟨h n ((le_max_right _ _).trans hl.le) c hc hg,(le_max_left _ _).trans hl.le⟩

theorem reduction (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t)
    (he : escapes P K t) (hr : RightCover P K t) (hc : Target P K c) (N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ e, fails P K e z → ∃ n ≥ N, trial c z n ≤ e.gap z := by
  obtain ⟨s,hs,hf,hi⟩ := hr
  filter_upwards [hi,only_target hp hk ht he hs hf N,self_mem_nhdsWithin] with z hz hu hzt
  intro e he
  obtain ⟨f,hf,n,hn,hi,hg⟩ := hz e he
  obtain ⟨hh,hl⟩ := hu f hf n hn hi (hg.trans_lt he.2.2)
  have hz' : 0 ≤ z := zero_le_one.trans (ht.trans (le_of_lt hzt))
  exact ⟨n,hl,(hc.equal hh hz' hn).2.trans_le hg⟩

end Patterns.Weighted.Turning
