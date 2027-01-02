import Patterns.FifthFamily

/-!
# Exactly which minimizing lengths occur through weight 35?

The cutoff 913 is sharp. Every length from there on is the unique
minimizer on an open interval below 35. No smaller length can even
tie in the fifth score in this window.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Family Set

theorem length_floor {Z : ℝ} (w : Family Z) (hb : w.base = true)
    (hs : w.start = true) (hp : w.a+w.b = 2) (hle : w.z ≤ 35)
    {n : ℕ} (hn : n ∈ winners w) : 913 ≤ n := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  have hw : t < w.z := by
    by_contra! h
    rw [none w ht he hb hs hp h] at hn
    exact (Set.notMem_empty n hn)
  obtain ⟨i,hi,_⟩ := (partition ht he).mpr hw
  have hl : 889 ≤ i := by
    by_contra! h
    have hr := (switch_anti.antitone (show i ≤ 888 by omega)).trans hi.1
    exact (show (35:ℝ) < switch 888 from lt_trans (by norm_num) around_35.1.1).not_ge
      (hr.trans hle)
  rcases (winners_iff w hb hs hp hi n).mp hn with h|⟨h,_⟩ <;> omega

theorem window (n : ℕ) :
    913 ≤ n ↔ ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 35 ∧
      ∀ z ∈ Ioo a b, ∀ w : Family z, w.base = true → w.start = true →
        w.a+w.b = 2 → w.z = z → winners w = {n} := by
  constructor
  · intro hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 24 ≤ n by omega)
    obtain ⟨b,hb,h⟩ := each_length i
    have h₃₅ := lt_trans around_35.2.2 (by norm_num : (3499946638700073:ℝ)/10^14 < 35)
    have hi := (switch_anti.antitone (by omega : 889 ≤ i)).trans_lt h₃₅
    exact ⟨switch i,min b 35,(switch_spec i).1,lt_min hb hi,min_le_right _ _,
      fun z hz => h z ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩⟩
  rintro ⟨a,b,ha,hab,hb,h⟩
  obtain ⟨z,ha',hb'⟩ := exists_between hab
  let w := shortest 2 (by decide) z (ha.trans ha').le
  exact length_floor w rfl rfl rfl (hb'.le.trans hb)
    (by rw [h z ⟨ha',hb'⟩ w rfl rfl rfl rfl]; exact mem_singleton n)

end Patterns.Weighted.Fifth.Steps
