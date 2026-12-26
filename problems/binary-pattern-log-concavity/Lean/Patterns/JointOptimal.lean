import Patterns.JointBoundary
import Mathlib.Data.Set.Finite.Lemmas

/-!
# From a list of columns to a finite minimum

A column list only needs to match or improve strict violations.
When one witness beats its entire tail, a box of bounded lengths
contains a global minimizer. All comparisons within this box are
constant between a finite set of algebraic cutting points.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Filter Topology

def covers (P K : ℕ) (s : Set Center) (z : ℝ) : Prop :=
  ∀ d, fails P K d z → ∃ c ∈ s, ∃ n : ℕ, 1 ≤ n ∧
    0 < counts c z n c.k ∧ trial c z n ≤ d.gap z

def controls (P K N : ℕ) (z : ℝ) : Prop :=
  (∃ d, fails P K d z) ∧ ∀ d, fails P K d z →
    ∃ c ∈ box P K N, fails P K c z ∧ c.gap z ≤ d.gap z

def optimizer (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  c.fits P K ∧ 0 < c.row z c.k ∧ IsLeast (values P K z) (c.gap z)

def winner (P K N : ℕ) (c : Center) (z : ℝ) : Prop :=
  c ∈ box P K N ∧ fails P K c z ∧
    ∀ d ∈ box P K N, ¬(0 < d.row z d.k ∧ 0 < c.row z c.k ∧ d.gap z < c.gap z)

variable {P K N : ℕ} {z t : ℝ} {s : Set Center} {c d : Center}

theorem covers.detect (h : covers P K s z) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    detects P K s z := by
  intro hx
  obtain ⟨d,hd⟩ := (failure_iff hp hk hz).mp hx
  obtain ⟨c,hc,n,hn,hi,hg⟩ := h d hd
  exact ⟨c,hc,n,hn,hi,hg.trans_lt hd.2.2⟩

theorem covers.truncate (h : covers P K s z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hf : ∀ c ∈ s, c.fits P K) (hd : fails P K d z)
    (ht : ∀ n ≥ N, ∀ c ∈ s, 0 < counts c z n c.k ∧ d.gap z < trial c z n) :
    controls P K (max N d.n) z := by
  refine ⟨⟨d,hd⟩,?_⟩
  intro a ha
  rcases le_or_gt (d.gap z) (a.gap z) with hb|hb
  · exact ⟨d,bounded_test d hp hk hd.1 (le_max_right _ _) hd.2.1 hd.2.2.le,hd,hb⟩
  obtain ⟨c,hc,n,hn,hi,hg⟩ := h a ha
  have hl : n < N := lt_of_not_ge fun h' => (ht n h' c hc).2.not_ge (hg.trans hb.le)
  let e := resize c n hn
  have he : fails P K e z := ⟨hf c hc,hi,hg.trans_lt ha.2.2⟩
  exact ⟨e,bounded_test e hp hk he.1 (hl.le.trans (le_max_left _ _)) he.2.1 he.2.2.le,he,hg⟩

theorem controls.exists_winner (h : controls P K N z) : ∃ d, winner P K N d z := by
  let S := {c ∈ box P K N | fails P K c z}
  have hs : S.Finite := (box_finite P K N).subset fun _ hc => hc.1
  obtain ⟨d,hd⟩ := h.1
  obtain ⟨a,ha,hf,_⟩ := h.2 d hd
  obtain ⟨b,hb,he⟩ := Set.exists_min_image S (fun c => c.gap z) hs ⟨a,ha,hf⟩
  refine ⟨b,hb.1,hb.2,?_⟩
  rintro c hc ⟨hi,_,hg⟩
  exact hg.not_ge (he c ⟨hc,hc.1,hi,hg.trans hb.2.2.2⟩)

theorem winner.global (h : winner P K N c z) (hc : controls P K N z) :
    optimizer P K c z := by
  have hf := h.2.1
  refine ⟨hf.1,hf.2.1,⟨c,hf.1,hf.2.1,rfl⟩,?_⟩
  rintro x ⟨d,hd,hi,rfl⟩
  by_contra! hg
  obtain ⟨a,ha,hh,hl⟩ := hc.2 d ⟨hd,hi,hg.trans hf.2.2⟩
  exact h.2.2 a ha ⟨hh.2.1,hf.2.1,hl.trans_lt hg⟩

theorem winner_pieces (P K N : ℕ) (c : Center) : Pieces (winner P K N c) := by
  apply (Pieces.const (c ∈ box P K N)).both
  apply (fails_pieces P K c).both
  exact Pieces.all (box_finite P K N)
    (p:=fun d z => ¬(0 < d.row z d.k ∧ 0 < c.row z c.k ∧ d.gap z < c.gap z))
    (fun d _ => (comparison_pieces d c).neg)

theorem eventual_optimizer (ht : 0 ≤ t)
    (h : ∀ᶠ z in 𝓝[>] t, controls P K N z) :
    ∃ c, ∀ᶠ z in 𝓝[>] t, optimizer P K c z := by
  have hw : ∃ c ∈ box P K N, ∀ᶠ z in 𝓝[>] t, winner P K N c z := by
    by_contra h'
    have hn : ∀ᶠ z in 𝓝[>] t, ∀ c ∈ box P K N, ¬winner P K N c z := by
      refine (eventually_all_finite (box_finite P K N)).mpr ?_
      intro c hc
      exact ((winner_pieces P K N c).right ht).resolve_left fun he => h' ⟨c,hc,he⟩
    obtain ⟨z,hz,hz'⟩ := (h.and hn).exists
    obtain ⟨d,hd⟩ := hz.exists_winner
    exact hz' d hd.1 hd
  obtain ⟨d,_,hd⟩ := hw
  exact ⟨d,(hd.and h).mono fun _ he => he.1.global he.2⟩

end Patterns.Weighted.Joint
