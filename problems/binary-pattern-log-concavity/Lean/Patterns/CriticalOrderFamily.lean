import Patterns.CriticalOrderWindow
import Patterns.CriticalOrderContacts

/-!
# All failing centers and all optimizers in a fixed score band

There is one neighborhood for the full classification at a given
score bound. A target stands for every split at the prescribed
orientation, pattern length and score.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

variable {P K J : ℕ} {c d : Center} {t z : ℝ}

/-- A neighborhood where any failure in the band is on the target tail. -/
structure AtWeight (h : Switches P K c t) (J : ℕ) (z : ℝ) : Prop where
  near : h.Near z
  inc : firstOddAtLeast K ≤ J
  focus : ∀ d : Center, d.k ≤ J → fails P K d z → Target P K d ∧ h.N ≤ d.n

namespace Switches

variable (h : Switches P K c t)

include h in
theorem hp : 1 ≤ P := by
  have h' := h.target
  exact h'.length ▸ c.hp

theorem eventual (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (he : NoFixed P K J t) :
    ∀ᶠ z in 𝓝[>] t, AtWeight h J z := by
  have ht := root_ge_one h.hp hk h.root_pos h.root
  filter_upwards [h.right,he.restrict h.hp hk ht h.N] with z hz hr
  exact ⟨hz,hj,hr⟩

theorem every (hk : 1 ≤ K) (he : escapes P K t) (hj : firstOddAtLeast K ≤ J) :
    ∀ᶠ z in 𝓝[>] t, AtWeight h J z :=
  h.eventual hk hj (of_escapes he J)

end Switches

namespace AtWeight

variable {h : Switches P K c t} (r : AtWeight h J z)
include r

theorem failures (d : Center) :
    d.k ≤ J ∧ fails P K d z ↔ Target P K d ∧ h.firstLengthAt z ≤ d.n := by
  have hz := (h.root_pos.trans r.near.2).le
  constructor
  · rintro ⟨hi,hf⟩
    obtain ⟨hd,hn⟩ := r.focus d hi hf
    have hg : trial c z d.n = d.gap z := (h.target.equal hd hz d.hn).2
    exact ⟨hd,(h.failure_iff r.near hn).mp (hg.trans_lt hf.2.2)⟩
  rintro ⟨hd,hn⟩
  have hn' := (h.first_large r.near).trans hn
  obtain ⟨hs,hg⟩ := h.target.equal hd hz d.hn
  exact ⟨hd.score.trans_le r.inc,hd.fits,(h.live r.near hn').trans_eq hs,
    hg.symm.trans_lt ((h.failure_iff r.near hn').mpr hn)⟩

theorem earliest (d : Center) :
    bandFirst P K J d z ↔ Target P K d ∧ d.n = h.firstLengthAt z := by
  constructor
  · rintro ⟨hi,hf,hm⟩
    obtain ⟨hd,hn⟩ := (r.failures d).mp ⟨hi,hf⟩
    have ht := h.target.resize _ (h.start.trans_le (h.first_large r.near))
    obtain ⟨hu,hv⟩ := (r.failures _).mpr ⟨ht,le_rfl⟩
    exact ⟨hd,(hm _ hu hv).antisymm hn⟩
  rintro ⟨hd,hn⟩
  obtain ⟨hi,hf⟩ := (r.failures d).mpr ⟨hd,hn.ge⟩
  exact ⟨hi,hf,fun e hj he => hn.trans_le ((r.failures e).mp ⟨hj,he⟩).2⟩

theorem member {n : ℕ} (hn : h.N ≤ n) : trial c z n ∈ scores P K J z :=
  ⟨resize c n (h.start.trans_le hn),h.target.fits,h.target.score.trans_le r.inc,h.live r.near hn,rfl⟩

theorem least : IsLeast (scores P K J z) (h.winningValue z) := by
  have hm := h.minimizes r.near
  refine ⟨r.member hm.1,?_⟩
  rintro _ ⟨d,hd,hi,hs,rfl⟩
  by_contra! hl
  obtain ⟨ht,hn⟩ := r.focus d hi ⟨hd,hs,hl.trans (h.improvement r.near)⟩
  have hg : trial c z d.n = d.gap z :=
    (h.target.equal ht (h.root_pos.trans r.near.2).le d.hn).2
  exact hl.not_ge ((hm.2 d.n hn).trans_eq hg)

theorem winners (d : Center) :
    bandBest P K J d z ↔ Target P K d ∧ h.Chosen z d.n := by
  have hz := (h.root_pos.trans r.near.2).le
  rw [← h.choices r.near]
  constructor
  · rintro ⟨hi,hd,hs,ho⟩
    obtain ⟨ht,hn⟩ := r.focus d hi ⟨hd,hs,(ho.2 r.least.1).trans_lt (h.improvement r.near)⟩
    have hg : trial c z d.n = d.gap z := (h.target.equal ht hz d.hn).2
    exact ⟨ht,hn,fun m hm => hg.trans_le (ho.2 (r.member hm))⟩
  rintro ⟨ht,hm⟩
  obtain ⟨hs,hg⟩ := h.target.equal ht hz d.hn
  change trial c z d.n = d.gap z at hg
  have hl : h.winningValue z = trial c z d.n :=
    ((h.minimizes r.near).2 _ hm.1).antisymm (hm.2 _ (h.minimizes r.near).1)
  refine ⟨ht.score.trans_le r.inc,ht.fits,(h.live r.near hm.1).trans_eq hs,?_⟩
  rw [← hg,← hl]
  exact r.least

end AtWeight

end Patterns.Weighted.CriticalOrder
