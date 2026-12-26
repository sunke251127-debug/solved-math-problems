import Patterns.FifthMinimum

/-!
# The minimizing lengths as a set

The result includes the empty set at and below the septic root,
a singleton inside each weight interval, and exactly two consecutive
lengths at a switch. Every sufficiently large integer is visited as
the weight decreases to the root.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Filter Topology

variable {Z : ℝ} (w : Family Z) {i : ℕ} {t z : ℝ}

/-- The original positive-center restriction is part of the definition. -/
def winners : Set ℕ :=
  {m | 0 < w.words m 5 ∧
    ∀ n : ℕ, 0 < w.words n 5 → w.gap false m 5 ≤ w.gap false n 5}

theorem none (ht : 0 < t) (he : septic t = 0) (hb : w.base = true)
    (hs : w.start = true) (hp : w.a+w.b = 2) (hz : w.z ≤ t) : winners w = ∅ := by
  obtain ⟨hg,hn⟩ := (tail_iff w hb hs hp ht he 0).mpr hz
  apply Set.eq_empty_of_forall_notMem
  intro m hm
  have hle := hg.1 (show w.gap false m 5 ∈ tail w 0 from ⟨m,Nat.zero_le m,hm.1,rfl⟩)
  have hge : w.gap false m 5 ∈ lowerBounds (tail w 0) := by
    rintro _ ⟨n,_,hi,rfl⟩
    exact hm.2 n hi
  exact hn ⟨m,Nat.zero_le m,hm.1,le_antisymm hle (hg.2 hge)⟩

theorem winners_iff (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hz : w.z ∈ band i) (n : ℕ) :
    n ∈ winners w ↔ n = i+24 ∨ n = i+25 ∧ w.z = switch i := by
  obtain ⟨hi,h⟩ := words_minimum w hb hs hp hz
  constructor
  · intro hn
    exact (h n hn.1).2.mp (le_antisymm (h n hn.1).1 (hn.2 _ hi))
  intro he
  have hn : 0 < w.words n 5 := by
    rcases he with rfl|⟨rfl,_⟩
    · exact hi
    · exact (literal w hb hs hp (i+13)).1
  refine ⟨hn,?_⟩
  intro m hm
  exact ((h n hn).2.mpr he).symm.trans_le (h m hm).1

theorem tie (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hz : w.z = switch i) : winners w = {i+24,i+25} := by
  have h : w.z ∈ band i := hz.symm ▸ at_switch i
  ext n
  rw [winners_iff w hb hs hp h]
  simp [hz]

theorem single (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hz : w.z ∈ band i) (hlt : switch i < w.z) : winners w = {i+24} := by
  ext n
  rw [winners_iff w hb hs hp hz]
  simp [hlt.ne']

/-- An open interval of activities has this length as its unique winner.
The outermost interval at length 24 is unbounded. -/
theorem each_length (i : ℕ) :
    ∃ b : ℝ, switch i < b ∧ ∀ z ∈ Ioo (switch i) b,
      ∀ (w : Family z), w.base = true → w.start = true → w.a+w.b = 2 →
        w.z = z → winners w = {i+24} := by
  have hw : ∃ b : ℝ, switch i < b ∧ Ioo (switch i) b ⊆ band i := by
    cases i with
    | zero =>
      rw [band_zero]
      exact ⟨_,lt_add_one _,fun _ hz => hz.1.le⟩
    | succ i =>
      rw [band_succ]
      exact ⟨_,switch_anti (Nat.lt_succ_self i),fun _ hz => ⟨hz.1.le,hz.2⟩⟩
  obtain ⟨b,hb,hs⟩ := hw
  refine ⟨b,hb,?_⟩
  intro z hz u he hf hp hu
  exact single u he hf hp (hu.symm ▸ hs hz) (hu.symm ▸ hz.1)

/-- No finite list of lengths can cover a right neighborhood of the root. -/
theorem escape (ht : 0 < t) (he : septic t = 0) (N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ (w : Family z), w.base = true → w.start = true →
      w.a+w.b = 2 → w.z = z → (winners w).Nonempty ∧ ∀ n ∈ winners w, N < n := by
  have hs : ∀ᶠ z in 𝓝[>] t, z < switch N :=
    (gt_mem_nhds (switch_gt ht he N)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs,self_mem_nhdsWithin] with z hz hzt
  intro u hb hu hp hw
  obtain ⟨i,hi,_⟩ := (partition ht he).mpr (show t < z from hzt)
  have hni : N < i := lt_of_not_ge fun h => hz.not_ge ((switch_anti.antitone h).trans hi.1)
  have e := winners_iff u hb hu hp (show u.z ∈ band i from hw.symm ▸ hi)
  refine ⟨⟨i+24,(e _).mpr (.inl rfl)⟩,?_⟩
  intro n hn
  rcases (e n).mp hn with h|⟨h,_⟩ <;> omega

end Patterns.Weighted.Fifth.Steps
