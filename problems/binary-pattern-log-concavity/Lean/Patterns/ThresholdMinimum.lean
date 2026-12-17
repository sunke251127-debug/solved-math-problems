import Patterns.ThresholdSigns

/-! Two neighboring tests are sufficient at every scale, including lengths
which are too large to enumerate. Positions below six have zero weight. -/

noncomputable section
namespace Patterns.Weighted.Threshold

variable {Z z : ℝ} {j : ℕ} (w : Family Z)

theorem third_support (hb : w.base = true) (hu : w.start = true) (hp : w.a+w.b = 1)
    (hz : 0 < w.z) (n : ℕ) : 0 < w.words n 3 ↔ 6 ≤ n := by
  rcases le_or_gt 6 n with h | h
  · obtain ⟨x,rfl⟩ : ∃ x, n=x+6 := ⟨n-6, by omega⟩
    exact iff_of_true (third_gap w hb hu hp hz x).1 h
  have he : w.words n 3 = 0 := by
    rcases n with _|n
    · rfl
    rw [w.words_eq_entry _ _ (by omega), entry, hp]
    have he : w.model.boundary = 0 := by simp [Family.model, hb, hu]
    have hr : w.model.rowShift = 0 := by simp [Family.model, hb, hu]
    have hd : w.model.degreeShift = 1 := by simp [Family.model, hb, hu]
    have ho : w.offset = 0 := by simp [Family.offset, hb, hu]
    simp only [hr, hd, ho, row, Finset.sum_range_one, he, zero_mul, add_zero, shifted]
    simp (disch := omega) [Nat.choose_eq_zero_of_lt]
  simp [he, h.not_ge]

theorem neighbor_sign (x : ℕ) (hz : 0 < z) :
    (value (x+1 : ℕ) z < value x z ↔ step x z < 0) ∧
    (value x z = value (x+1 : ℕ) z ↔ step x z = 0) ∧
    (value x z < value (x+1 : ℕ) z ↔ 0 < step x z) := by
  have h : 0 < 5*((x : ℝ)+1)*(x+2)*(x+3)*(x+4)*center x z^2*center (x+1) z^2 := by
    unfold center
    positivity
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · rw [← sub_neg, difference (Nat.cast_nonneg _) hz, div_lt_iff₀ h, zero_mul]
    constructor <;> intro e <;> linarith
  constructor
  · rw [eq_comm, ← sub_eq_zero, difference (Nat.cast_nonneg _) hz]
    simp [h.ne']
  · rw [← sub_pos, difference (Nat.cast_nonneg _) hz, div_pos_iff_of_pos_right h]
    constructor <;> intro e <;> linarith

private theorem chain {f : ℕ → ℝ} {a b : ℕ} (h : a < b)
    (hs : ∀ i, a ≤ i → i < b → f i < f (i+1)) : f a < f b := by
  induction b, h using Nat.le_induction with
  | base => exact hs a le_rfl (by omega)
  | succ i hi ih =>
    exact (ih fun j h1 h2 => hs j h1 (by omega)).trans (hs i (by omega) (by omega))

private theorem left_strict (hz : 22/5 ≤ z) (ht : z ≤ 9/2)
    (h : step j z ≤ 0) {x : ℕ} (hx : x < j) : value j z < value x z := by
  apply neg_lt_neg_iff.mp
  refine chain (f := fun i => -value i z) hx ?_
  intro i _ hi
  apply neg_lt_neg
  apply (neighbor_sign i (by linarith : 0 < z)).1.mpr
  exact lt_of_not_ge fun e => h.not_gt
    (step_length (by positivity) (by exact_mod_cast hi : (i : ℝ) < j) hz ht e)

private theorem right_strict (hz : 22/5 ≤ z) (ht : z ≤ 9/2)
    (h : 0 ≤ step j z) {x : ℕ} (hx : j+1 < x) : value (j+1 : ℕ) z < value x z := by
  refine chain (f := fun i => value i z) hx ?_
  intro i hi _
  apply (neighbor_sign i (by linarith : 0 < z)).2.2.mpr
  exact step_length (by positivity) (by exact_mod_cast (show j < i by omega) : (j : ℝ) < i)
    hz ht h

theorem strict_minimum (hz : 22/5 ≤ z) (ht : z ≤ 9/2)
    (hl : step j z < 0) (hr : 0 < step (j+1 : ℕ) z)
    (x : ℕ) (hne : x ≠ j+1) : value (j+1 : ℕ) z < value x z := by
  have hp : 0 < z := by linarith
  rcases lt_or_gt_of_ne hne with h|h
  · have a := (neighbor_sign j hp).1.mpr hl
    rcases eq_or_lt_of_le (show x ≤ j by omega) with rfl|hb
    · exact a
    · exact a.trans (left_strict hz ht hl.le hb)
  · have a := (neighbor_sign (j+1) hp).2.2.mpr hr
    rcases eq_or_lt_of_le (show j+1+1 ≤ x by omega) with rfl|hb
    · exact a
    · exact a.trans (right_strict hz ht hr.le hb)

theorem double_minimum (hz : 22/5 ≤ z) (ht : z ≤ 9/2) (hs : step j z = 0) :
    value j z = value (j+1 : ℕ) z ∧
      ∀ x : ℕ, x ≠ j → x ≠ j+1 → value j z < value x z := by
  have he := (neighbor_sign j (by linarith : 0 < z)).2.1.mpr hs
  refine ⟨he, fun x h1 h2 => ?_⟩
  rcases lt_or_gt_of_ne h1 with h|h
  · exact left_strict hz ht hs.le h
  · exact he.trans_lt (right_strict hz ht hs.ge (by omega))

theorem words_unique (hb : w.base = true) (hu : w.start = true) (hp : w.a+w.b = 1)
    (hz : 22/5 ≤ w.z) (ht : w.z ≤ 9/2) (hl : step j w.z < 0)
    (hr : 0 < step (j+1 : ℕ) w.z) :
    0 < w.words (j+7) 3 ∧ ∀ n, 0 < w.words n 3 → n ≠ j+7 →
      w.gap false (j+7) 3 < w.gap false n 3 := by
  have h : 0 < w.z := by linarith
  refine ⟨(third_gap w hb hu hp h (j+1)).1, fun n hn he => ?_⟩
  have h6 := (third_support w hb hu hp h n).mp hn
  obtain ⟨x,rfl⟩ : ∃ x, n=x+6 := ⟨n-6, by omega⟩
  rw [show j+7=j+1+6 by omega, (third_gap w hb hu hp h (j+1)).2,
    (third_gap w hb hu hp h x).2]
  exact strict_minimum hz ht hl hr x (by omega)

end Patterns.Weighted.Threshold
