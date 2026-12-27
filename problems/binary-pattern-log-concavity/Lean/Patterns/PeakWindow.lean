import Patterns.PeakOrder

/-!
# The improved window for all lower cutoffs

For p ≥ P, combine the exact finite certificates with the smooth
lower bound. The same depth factor works in both estimates.
-/

noncomputable section
namespace Patterns.Density.Peak
open Real Barrier Weighted

def certified (P : ℕ) : ℝ :=
  if P ≤ 55 then 1187190.2024 else if P = 56 then 1187224.0945 else 1187300

def improved (P : ℕ) := max (window P) (certified P)

variable {P p : ℕ} {x z d : ℝ}

theorem band_cost (hp : 14 ≤ p) (hP : P ≤ p) : DepthBound p (certified P) := by
  rcases eq_or_ne p 55 with rfl|h₁
  · rw [certified,if_pos hP]
    exact lower55
  rcases eq_or_ne p 56 with rfl|h₂
  · intro x z d hx h hz hd hl
    have hu : certified P ≤ 1187224.0945 := by
      unfold certified
      split
      · norm_num
      have he : P = 56 := by omega
      simp [he]
    exact (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans_lt (lower56 hx h hz hd hl)
  intro x z d hx h hz hd hl
  have hu : certified P ≤ 1187300 := by unfold certified; split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans_lt
    (others hp h₁ h₂ hx h hz hd hl)

theorem universal (P : ℕ) : 1187190.2024 ≤ improved P := by
  apply le_max_of_le_right
  unfold certified
  split_ifs <;> norm_num

theorem depth (hp : 0 < p) (hP : P ≤ p) (hx : 0 < x) (h : x < 1)
    (hz : 0 < z) (hd : 0 ≤ d) (hl : (1+d)*profile p x z ≤ 1) :
    improved P * exp (5.89*d) < z := by
  have hi : 14 ≤ p := by
    by_contra! ht
    have hu := short_profile hp (by omega) hx h hz
    linarith only [hu,hl,mul_nonneg hd (zero_le_one.trans hu.le)]
  unfold improved
  rcases le_total (window P) (certified P) with ht|ht
  · rw [max_eq_right ht]
    exact band_cost hi hP hx h hz hd hl
  rw [max_eq_left ht]
  exact (mul_le_mul_of_nonneg_right (window_le hp hP) (exp_pos _).le).trans_lt
    (depth_bound hp hx h hz hd hl)

theorem strict (hp : 0 < p) (hP : P ≤ p) (hx : 0 < x) (h : x < 1)
    (hz : 0 < z) (hu : z ≤ improved P) : 1 < profile p x z := by
  by_contra! ht
  have hb := depth hp hP hx h hz (le_refl 0) (by simpa using ht)
  simp only [mul_zero,exp_zero,mul_one] at hb
  exact hu.not_gt hb

theorem word_strict {Z : ℝ} (w : Family Z) (hP : P ≤ w.a+w.b)
    (hx : 0 < x) (h : x < 1) (hz : 0 < w.z) (hu : w.z ≤ improved P) :
    1 < wordProfile w x := by
  rw [wordProfile_eq w hx h hz]
  exact strict w.hp hP hx h hz hu

theorem dip_location (hp : 0 < p) (hx : 0 < x) (h : x < 1)
    (hz : 0 < z) (hu : z ≤ 1187300) (hd : profile p x z ≤ 1) :
    p = 55 ∨ p = 56 := by
  have hi : 14 ≤ p := by
    by_contra! ht
    exact hd.not_gt (short_profile hp (by omega) hx h hz)
  by_contra! hn
  have ht := others hi hn.1 hn.2 hx h hz (le_refl 0) (by simpa using hd)
  simp only [mul_zero,exp_zero,mul_one] at ht
  exact hu.not_gt ht

theorem only_first (hp : 0 < p) (hx : 0 < x) (h : x < 1)
    (hz : 0 < z) (hu : z ≤ 1187224.0945) (hd : profile p x z ≤ 1) :
    p = 55 := by
  rcases dip_location hp hx h hz (by linarith) hd with hi|rfl
  · exact hi
  have ht := lower56 hx h hz (le_refl 0) (by simpa using hd)
  simp only [mul_zero,exp_zero,mul_one] at ht
  exact (hu.not_gt ht).elim

theorem first_weight (P : ℕ) : improved P < firstWeight P := by
  obtain ⟨p,hp,hp',he⟩ := (firstWeight_min P).1
  exact max_lt (window_lt P) ((DepthBound.lt (band_cost hp' hp) hp').trans_eq he)

end Patterns.Density.Peak
