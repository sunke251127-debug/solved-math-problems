import Patterns.CriticalOrderSwitches
import Patterns.TurningValue

/-!
# Exact minimizers and first crossings in the tail

At a cut only the two adjacent lengths minimize. Between two
successive cuts there is one minimizing length. The first strict
failure uses the opposite tie convention.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology Set

namespace Switches

variable {P K m n : ℕ} {c : Center} {t s : ℝ} (h : Switches P K c t)

def firstAt (s : ℝ) := firstLength h.N h.v s
def bestAt (s : ℝ) := bestLength h.N h.w s
def value (s : ℝ) := trial c (weight t h.e s) (h.bestAt s)

theorem hit (hs : 0 < s) : Hit h.N h.v s (h.firstAt s) := h.firstCuts.first hs
theorem turn (hs : 0 < s) : Turn h.N h.w s (h.bestAt s) := h.nextCuts.best hs

theorem failure (hs : s ∈ Ioc 0 h.d) (hm : h.N ≤ m) :
    trial c (weight t h.e s) m < reference P K (weight t h.e s) ↔ h.firstAt s ≤ m := by
  rw [(h.first s (Ioc_subset_Icc_self hs) m hm).lt]
  have hn := h.hit hs.1
  constructor
  · exact fun hl => le_of_not_gt fun hi => hl.not_ge (hn.upper m hm hi)
  intro h'
  rcases h'.eq_or_lt with rfl|hl
  · exact hn.strict
  exact (h.firstCuts.anti _ hn.large m hl).trans hn.strict

private theorem earlier (hs : s ∈ Icc 0 h.d) (hn : Turn h.N h.w s n)
    (hm : h.N ≤ m) (hl : m < n) : trial c (weight t h.e s) n < trial c (weight t h.e s) m := by
  apply neg_lt_neg_iff.mp
  apply span (f:=fun i => -trial c (weight t h.e s) i) hl
  intro i hi hi'
  exact neg_lt_neg ((h.next s hs i (hm.trans hi)).gt.mpr (hn.strict i (hm.trans hi) hi'))

private theorem later (hs : s ∈ Icc 0 h.d) (hn : Turn h.N h.w s n)
    (hl : n+1 < m) : trial c (weight t h.e s) (n+1) < trial c (weight t h.e s) m := by
  apply span hl
  intro i hi _
  exact (h.next s hs i (hn.large.trans (by omega))).lt.mpr
    ((h.nextCuts.anti n hn.large i hi).trans_le hn.lower)

theorem minimum (hs : s ∈ Icc 0 h.d) (hn : Turn h.N h.w s n) :
    Minimum c h.N (weight t h.e s) n := by
  have hh : trial c (weight t h.e s) n ≤ trial c (weight t h.e s) (n+1) :=
    le_of_not_gt fun hl => hn.lower.not_gt ((h.next s hs n hn.large).gt.mp hl)
  refine ⟨hn.large,?_⟩
  intro m hm
  rcases lt_trichotomy m n with hl|rfl|hl
  · exact (h.earlier hs hn hm hl).le
  · exact le_rfl
  rcases (Nat.succ_le_of_lt hl).eq_or_lt with he|he
  · exact he ▸ hh
  exact hh.trans (h.later hs hn he).le

theorem minima (hs : s ∈ Icc 0 h.d) (hn : Turn h.N h.w s n) :
    Minimum c h.N (weight t h.e s) m ↔ m = n ∨ m = n+1 ∧ s = h.w n := by
  have hh := h.minimum hs hn
  constructor
  · intro hm
    have hg := hm.2 n hn.large
    rcases lt_trichotomy m n with hl|he|hl
    · exact ((h.earlier hs hn hm.1 hl).not_ge hg).elim
    · exact .inl he
    rcases (Nat.succ_le_of_lt hl).eq_or_lt with he|he
    · right
      refine ⟨he.symm,(h.next s hs n hn.large).eq.mp ?_⟩
      rw [← he] at hg
      exact (hh.2 _ (hn.large.trans (Nat.le_succ _))).antisymm hg
    exact (((hh.2 _ (hn.large.trans (Nat.le_succ _))).trans_lt (h.later hs hn he)).not_ge hg).elim
  rintro (rfl|⟨rfl,he⟩)
  · exact hh
  refine ⟨hn.large.trans (Nat.le_succ _),?_⟩
  rw [← (h.next s hs n hn.large).eq.mpr he]
  exact hh.2

theorem best (hs : s ∈ Ioc 0 h.d) :
    Minimum c h.N (weight t h.e s) (h.bestAt s) :=
  h.minimum (Ioc_subset_Icc_self hs) (h.turn hs.1)

theorem below (hs : s ∈ Ioc 0 h.d) :
    h.value s < reference P K (weight t h.e s) := by
  have hf := (h.hit hs.1).large
  exact ((h.best hs).2 _ hf).trans_lt ((h.failure hs hf).mpr le_rfl)

theorem inside (hn : h.N ≤ n) : h.w n ∈ Ioo 0 h.d := by
  simpa only [zero_add] using h.nextCuts.inside n hn

theorem tie (hn : h.N ≤ n) :
    Minimum c h.N (weight t h.e (h.w n)) m ↔ m = n ∨ m = n+1 := by
  simpa only [and_true] using h.minima (m:=m) (Ioo_subset_Icc_self (h.inside hn))
    (h.nextCuts.tie hn)

theorem solo (hn : h.N ≤ n) (hs : s ∈ Ioo (h.w (n+1)) (h.w n)) :
    Minimum c h.N (weight t h.e s) m ↔ m = n+1 := by
  have ht := h.nextCuts.between hn (Ioo_subset_Ico_self hs)
  have hc : s ∈ Icc 0 h.d :=
    ⟨((h.inside (hn.trans (Nat.le_succ _))).1.trans hs.1).le,
      (hs.2.trans (h.inside hn).2).le⟩
  simp only [h.minima hc ht,hs.1.ne',and_false,or_false]

end Switches

end Patterns.Weighted.CriticalOrder
