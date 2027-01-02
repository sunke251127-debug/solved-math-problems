import Patterns.FifthCrossing

/-!
# Exact minimizing lengths on the entire supercritical ray

Index i refers to word length i+24. The least minimizing length selects
a half-open interval. The left endpoint is shared with the next length,
and no third length can tie. All results concern score five of the
descending four-letter extras.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Filter Topology

/-- The region where i+24 is the least minimizing length. -/
def band (i : ℕ) : Set ℝ := {z | switch i ≤ z ∧ ∀ j, j < i → z < switch j}

variable {i j : ℕ} {t z : ℝ}

theorem band_zero : band 0 = Ici (switch 0) := by ext; simp [band]

theorem band_succ (i : ℕ) : band (i+1) = Ico (switch (i+1)) (switch i) := by
  ext z
  exact ⟨fun h => ⟨h.1,h.2 i (by omega)⟩, fun h =>
    ⟨h.1,fun _ hj => h.2.trans_le (switch_anti.antitone (Nat.le_of_lt_succ hj))⟩⟩

theorem at_switch (i : ℕ) : switch i ∈ band i :=
  ⟨le_rfl,fun _ hj => switch_anti hj⟩

theorem band_pos (hz : z ∈ band i) : 0 < z := (switch_spec i).1.trans_le hz.1

theorem band_unique (hi : z ∈ band i) (hj : z ∈ band j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.1.not_gt (hj.2 i h)).elim
  · exact h
  · exact (hj.1.not_gt (hi.2 j h)).elim

theorem partition (ht : 0 < t) (he : septic t = 0) :
    (∃! i, z ∈ band i) ↔ t < z := by
  constructor
  · rintro ⟨i,hi,_⟩
    exact (switch_gt ht he i).trans_le hi.1
  intro hz
  obtain ⟨i,hi⟩ := ((switch_limit ht he).eventually_lt_const hz).exists
  have h : ∃ i, switch i ≤ z := ⟨i,hi.le⟩
  have hf : z ∈ band (Nat.find h) :=
    ⟨Nat.find_spec h,fun j hj => lt_of_not_ge (Nat.find_min h hj)⟩
  exact ⟨_,hf,fun _ hx => band_unique hx hf⟩

private theorem before (hz : z ∈ band i) {x : ℕ} (hx : x < i+12) :
    G z (x+1) < G z x := by
  rcases lt_or_ge x 12 with h|h
  · exact early (band_pos hz) h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ((adjacent (band_pos hz) j).1).mpr (hz.2 j (by omega))

private theorem after (hz : z ∈ band i) {x : ℕ} (hx : i+12 < x) :
    G z x < G z (x+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 12 ≤ x by omega)
  exact (adjacent (band_pos hz) j).2.2.mpr
    ((switch_anti (by omega : i < j)).trans_le hz.1)

private theorem left_strict (hz : z ∈ band i) {x : ℕ} (hx : x < i+12) :
    G z (i+12) < G z x := by
  have h : ∀ n, x+1 ≤ n → n ≤ i+12 → G z n < G z x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => before hz hx
    | succ n hn ih =>
      intro he
      exact (before hz (by omega : n < i+12)).trans (ih (by omega))
  exact h _ hx le_rfl

private theorem right_strict (hz : z ∈ band i) {x : ℕ} (hx : i+13 < x) :
    G z (i+13) < G z x := by
  induction x, hx using Nat.le_induction with
  | base => exact after hz (by omega)
  | succ n hn ih => exact ih.trans (after hz (by omega))

theorem minimum (hz : z ∈ band i) (x : ℕ) :
    G z (i+12) ≤ G z x ∧
      (G z (i+12) = G z x ↔ x = i+12 ∨ x = i+13 ∧ z = switch i) := by
  have h := adjacent (band_pos hz) i
  have hle : G z (i+12) ≤ G z (i+13) := le_of_not_gt fun e => hz.1.not_gt (h.1.mp e)
  rcases lt_trichotomy x (i+12) with ha|ha|ha
  · have he := left_strict hz ha
    exact ⟨he.le,iff_of_false he.ne (by omega)⟩
  · subst x
    exact ⟨le_rfl,iff_of_true rfl (.inl rfl)⟩
  rcases (show i+13 ≤ x by omega).eq_or_lt with hb|hb
  · subst x
    exact ⟨hle,by simpa only [show i+13 ≠ i+12 by omega, false_or, true_and,
      eq_self] using h.2.1⟩
  · have he := hle.trans_lt (right_strict hz hb)
    exact ⟨he.le,iff_of_false he.ne (by omega)⟩

variable {Z : ℝ} (w : Family Z)

/-- Exact comparison with every literal positive center, including the
lengths shorter than the polynomial expansion. -/
theorem words_minimum (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hz : w.z ∈ band i) :
    0 < w.words (i+24) 5 ∧ ∀ n : ℕ, 0 < w.words n 5 →
      w.gap false (i+24) 5 ≤ w.gap false n 5 ∧
      (w.gap false (i+24) 5 = w.gap false n 5 ↔ n = i+24 ∨ n = i+25 ∧ w.z = switch i) := by
  obtain ⟨hi,he⟩ := literal w hb hs hp (i+12)
  refine ⟨hi,?_⟩
  intro n hn
  rw [all_lengths w hb hs hp n hn,show i+24 = i+12+12 by omega,he]
  have h := minimum hz (n-12)
  exact ⟨h.1,h.2.trans (or_congr (by omega) (and_congr (by omega) Iff.rfl))⟩

theorem classification (ht : 0 < t) (he : septic t = 0)
    (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2) (hz : t < w.z) :
    ∃! i, w.z ∈ band i ∧ 0 < w.words (i+24) 5 ∧ ∀ n : ℕ, 0 < w.words n 5 →
      w.gap false (i+24) 5 ≤ w.gap false n 5 ∧
      (w.gap false (i+24) 5 = w.gap false n 5 ↔ n = i+24 ∨ n = i+25 ∧ w.z = switch i) := by
  obtain ⟨i,hi,hu⟩ := (partition ht he).mpr hz
  exact ⟨i,⟨hi,words_minimum w hb hs hp hi⟩,fun _ hj => hu _ hj.1⟩

end Patterns.Weighted.Fifth.Steps
