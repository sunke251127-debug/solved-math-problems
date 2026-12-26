import Patterns.FifthDifference

/-!
# The fifth gap as a sequence of lengths

G z x is the unmodified scaled gap at n = x + 12. Its adjacent
difference has the sign of the polynomial R in x and 1/z. Below
length twelve every supported gap agrees with the value at twelve.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Axis Filter Topology Low Family

variable {Z : ℝ} (w : Family Z) {z t : ℝ}

def G (z : ℝ) (x : ℕ) : ℝ :=
  6 * (1 - 6/7 * (left x z * right x z / center x z^2))

theorem center_pos (hz : 0 ≤ z) (x : ℕ) : 0 < center x z := by
  unfold center
  positivity

theorem literal (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2) (x : ℕ) :
    0 < w.words (x+12) 5 ∧ w.gap false (x+12) 5 = G w.z x := by
  obtain ⟨ha,hb',hc⟩ := three_entries w hb hs hp x
  have h := center_pos w.hz x
  constructor
  · rw [hb']
    positivity
  · norm_num only [Family.gap,show 5-1=4 by rfl,show 5+1=6 by rfl,
      ha,hb',hc,Bool.false_eq_true,if_false,Nat.cast_ofNat]
    unfold G
    field_simp
    ring

theorem all_lengths (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (n : ℕ) (hi : 0 < w.words n 5) : w.gap false n 5 = G w.z (n-12) := by
  rcases lt_or_ge n 12 with hn|hn
  · have hn' : 1 ≤ n := by
      by_contra! h
      simp [words,count,show n = 0 by omega] at hi
    let c := Center.ofFamily w n 5 hn' (by decide)
    have h6 : w.words n 6 = 0 := by
      refine le_antisymm (le_of_not_gt fun hu => ?_) (c.row_nonneg 6 w.hz)
      have hc := (c.support_fixed w.hz (show 2 ≤ c.p from hp.ge) 6).mp hu
      change 2*6 + (if w.base then 1 else 0) ≤ n at hc
      omega
    norm_num [Family.gap,h6,G,show n-12 = 0 by omega,right]
  · have h := (literal w hb hs hp (n-12)).2
    rwa [Nat.sub_add_cancel hn] at h

theorem limit (hz : 0 ≤ z) :
    Tendsto (G z) atTop (𝓝 (oddGap 5 (z/2^2))) := by
  let w := shortest 2 (by decide) z hz
  have e : column w.model (w.correction false) 5 = oddGap 5 (z/2^2) := by
    simpa using (limit_eq (P:=2) (j:=5) (z:=z) w rfl rfl rfl rfl (by decide))
  have h := w.gap_tendsto false 5 (by decide)
  rw [e] at h
  apply (h.comp (tendsto_add_atTop_nat 12)).congr'
  filter_upwards with n
  exact (literal w rfl rfl rfl n).2

theorem at_root (ht : 0 < t) (he : septic t = 0) (x : ℕ) :
    oddGap 5 (t/2^2) < G t x := by
  let w := shortest 2 (by decide) t ht.le
  obtain ⟨hi,h⟩ := literal w rfl rfl rfl x
  exact (Fifth.strict w rfl rfl rfl he.le _ hi).trans_eq h

theorem past_root (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    ∀ᶠ x in atTop, G z x < oddGap 5 (z/2^2) := by
  let w := shortest 2 (by decide) z (ht.trans hz).le
  have hh : 0 < septic z :=
    lt_of_not_ge fun hn => hz.not_ge ((range_iff ht he (ht.trans hz).le).mp hn)
  have hf := (tendsto_add_atTop_nat 12).eventually (above w rfl rfl rfl hh)
  filter_upwards [hf] with x hx
  exact (literal w rfl rfl rfl x).2.symm.trans_lt hx.2

def multiplier (x : ℕ) (z : ℝ) :=
  36/7 / (center x z^2 * center ((x:ℝ)+1) z^2) * z^9 * 4

theorem difference (hz : 0 < z) (x : ℕ) :
    0 < multiplier x z ∧ G z x - G z (x+1) = multiplier x z * R x (1/z) := by
  have h := center_pos hz.le x
  have h' := center_pos hz.le (x+1)
  push_cast at h'
  unfold multiplier
  refine ⟨by positivity,?_⟩
  rw [mul_assoc _ 4, mul_assoc _ _ (4 * _), ← identity _ hz]
  unfold G
  push_cast
  field_simp
  ring

theorem falls_iff (hz : 0 < z) (x : ℕ) :
    G z (x+1) < G z x ↔ 0 < R x (1/z) := by
  obtain ⟨hp,he⟩ := difference hz x
  rw [← sub_pos,he,mul_pos_iff_of_pos_left hp]

theorem ties_iff (hz : 0 < z) (x : ℕ) :
    G z x = G z (x+1) ↔ R x (1/z) = 0 := by
  obtain ⟨hp,he⟩ := difference hz x
  rw [← sub_eq_zero,he,mul_eq_zero,or_iff_right hp.ne']

theorem rises_iff (hz : 0 < z) (x : ℕ) :
    G z x < G z (x+1) ↔ R x (1/z) < 0 := by
  obtain ⟨hp,he⟩ := difference hz x
  rw [← sub_neg,he]
  exact ⟨fun h => neg_of_mul_neg_right h hp.le, mul_neg_of_pos_of_neg hp⟩

end Patterns.Weighted.Fifth.Steps
