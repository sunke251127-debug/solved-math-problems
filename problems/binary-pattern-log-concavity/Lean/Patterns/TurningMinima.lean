import Patterns.TurningPositions

/-!
# No skipped lengths and no triple ties on the tail

We compare all integer lengths at each fixed weight. The argument
uses the exact signs of the adjacent differences throughout the
interval, including weights exactly on the boundary of a cell.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Low Filter Topology Set

def Minimum (c : Center) (N : ℕ) (z : ℝ) (n : ℕ) :=
  N ≤ n ∧ ∀ m ≥ N, trial c z n ≤ trial c z m

variable {P K N m n : ℕ} {c : Center} {t a d z : ℝ} {v w : ℕ → ℝ}

theorem span {f : ℕ → ℝ} (hm : m < n) (h : ∀ i ≥ m, i < n → f i < f (i+1)) :
    f m < f n := by
  induction n,hm using Nat.le_induction with
  | base => exact h m le_rfl (Nat.lt_succ_self _)
  | succ n hn ih =>
    exact (ih (fun i hi h' => h i hi (by omega))).trans (h n (by omega) (by omega))

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem failure_iff (hz : z ∈ Icc t (t+d)) (hn : Hit N v z n) (hm : N ≤ m) :
    trial c z m < reference P K z ↔ n ≤ m := by
  rw [(h.first z hz m hm).lt]
  constructor
  · exact fun hl => le_of_not_gt fun hi => hl.not_ge (hn.upper m hm hi)
  intro h'
  rcases h'.eq_or_lt with rfl|hl
  · exact hn.strict
  exact (h.firstCuts.anti n hn.large m hl).trans hn.strict

theorem left (hz : z ∈ Icc t (t+d)) (hn : Turn N w z n) (hm : N ≤ m) (hl : m < n) :
    trial c z n < trial c z m := by
  apply neg_lt_neg_iff.mp
  apply span (f:=fun i => -trial c z i) hl
  intro i hi hi'
  exact neg_lt_neg ((h.next z hz i (hm.trans hi)).gt.mpr (hn.strict i (hm.trans hi) hi'))

theorem right (hz : z ∈ Icc t (t+d)) (hn : Turn N w z n) (hl : n+1 < m) :
    trial c z (n+1) < trial c z m := by
  apply span hl
  intro i hi _
  exact (h.next z hz i (hn.large.trans (by omega))).lt.mpr
    ((h.nextCuts.anti n hn.large i hi).trans_le hn.lower)

theorem step (hz : z ∈ Icc t (t+d)) (hn : Turn N w z n) :
    trial c z n ≤ trial c z (n+1) :=
  le_of_not_gt fun hl => hn.lower.not_gt ((h.next z hz n hn.large).gt.mp hl)

theorem minimum (hz : z ∈ Icc t (t+d)) (hn : Turn N w z n) :
    Minimum c N z n := by
  refine ⟨hn.large,?_⟩
  intro m hm
  rcases lt_trichotomy m n with hl|rfl|hl
  · exact (h.left hz hn hm hl).le
  · exact le_rfl
  rcases (Nat.succ_le_of_lt hl).eq_or_lt with h'|h'
  · rw [← h']
    exact h.step hz hn
  exact (h.step hz hn).trans (h.right hz hn h').le

theorem all_minima (hz : z ∈ Icc t (t+d)) (hn : Turn N w z n) :
    Minimum c N z m ↔ m = n ∨ m = n+1 ∧ z = w n := by
  constructor
  · intro hm
    have hg := hm.2 n hn.large
    rcases lt_trichotomy m n with hl|he|hl
    · exact ((h.left hz hn hm.1 hl).not_ge hg).elim
    · exact .inl he
    rcases (Nat.succ_le_of_lt hl).eq_or_lt with he|he
    · right
      refine ⟨he.symm,(h.next z hz n hn.large).eq.mp ?_⟩
      rw [← he] at hg
      exact (h.step hz hn).antisymm hg
    exact (((h.step hz hn).trans_lt (h.right hz hn he)).not_ge hg).elim
  rintro (rfl|⟨rfl,he⟩)
  · exact h.minimum hz hn
  refine ⟨hn.large.trans (Nat.le_succ _),?_⟩
  rw [← (h.next z hz n hn.large).eq.mpr he]
  exact (h.minimum hz hn).2

theorem below (hz : z ∈ Ioc t (t+d)) (hn : Minimum c N z n) :
    trial c z n < reference P K z := by
  obtain ⟨m,hm,_⟩ := h.firstCuts.hit hz.1
  exact (hn.2 m hm.large).trans_lt
    ((h.first z (Ioc_subset_Icc_self hz) m hm.large).lt.mpr hm.strict)

theorem shared (hn : N ≤ n) :
    v n < w n ∧ (∀ m, Minimum c N (w n) m ↔ m = n ∨ m = n+1) := by
  have ht := h.nextCuts.tie hn
  have hz := h.nextCuts.inside n hn
  have hc := Ioo_subset_Icc_self hz
  refine ⟨(h.first _ hc _ hn).lt.mp (h.below (Ioo_subset_Ioc_self hz) (h.minimum hc ht)),?_⟩
  intro m
  simp only [h.all_minima hc ht, and_true]

theorem unique (hn : N ≤ n) (hz : z ∈ Ioo (w (n+1)) (w n)) :
    Minimum c N z m ↔ m = n+1 := by
  have ht := h.nextCuts.between hn (Ioo_subset_Ico_self hz)
  have hc : z ∈ Icc t (t+d) :=
    ⟨((h.nextCuts.inside (n+1) (by omega)).1.trans hz.1).le,
      (hz.2.trans (h.nextCuts.inside n hn).2).le⟩
  simp only [h.all_minima hc ht,hz.1.ne',and_false,or_false]

end Ladder
end Patterns.Weighted.Turning
