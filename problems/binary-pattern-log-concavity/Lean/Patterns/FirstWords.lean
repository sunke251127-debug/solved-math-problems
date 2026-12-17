import Patterns.FirstCover

/-! The four first-column determinants in literal word notation. -/

noncomputable section
namespace Patterns.Weighted.First

variable (w : Family)

def determinant (n : ℕ) :=
  ((1:ℝ)+w.model.degreeShift) * mass w.model w.model.rowShift *
    mass w.model (2+w.model.rowShift) * w.words n 1 ^ 2 -
  mass w.model (1+w.model.rowShift)^2 * ((1:ℝ)+w.model.degreeShift+1) *
    (w.words n 0 * w.words n 2)

private theorem s0 (n : ℕ) : shifted n 0 0 = 1 := by simp [shifted]

set_option maxHeartbeats 1500000

theorem up_det (n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = false) :
    determinant w n =
      let p := w.a+w.b
      let N := n-w.offset
      full p N (N-p:ℕ) (N-p*2:ℕ) (N-p*3:ℕ) w.z := by
  unfold determinant
  rw [low_words w n 0 hn (by decide), low_words w n 1 hn (by decide),
    low_words w n 2 hn (by decide)]
  norm_num [Family.model, hb, hu, mass, t0, t1, t2, t3, s0, s1, s2, s3, s4, s5]
  unfold full
  ring

theorem down_det (n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) (hu : w.start = true) :
    determinant w n =
      let p := w.a+w.b
      let N := n-w.offset
      middle p N (N-p:ℕ) (N-p*2:ℕ) w.z 1 := by
  unfold determinant
  rw [low_words w n 0 hn (by decide), low_words w n 1 hn (by decide),
    low_words w n 2 hn (by decide)]
  norm_num [Family.model, hb, hu, mass, t0, t1, t2, s0, s1, s2, s3, s4]
  unfold middle
  ring

theorem base_det (n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) (hu : w.start = false) :
    determinant w n =
      let p := w.a+w.b
      let N := n-w.offset
      middle p N (N-p:ℕ) (N-p*2:ℕ) w.z 0 := by
  unfold determinant
  rw [low_words w n 0 hn (by decide), low_words w n 1 hn (by decide),
    low_words w n 2 hn (by decide)]
  norm_num [Family.model, hb, hu, mass, t0, t1, t2, s0, s1, s2, s3, s4]
  unfold middle
  ring

theorem dual_det (n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = true) :
    determinant w n =
      let p := w.a+w.b
      let N := n-w.offset
      right p N (N-p:ℕ) (N-p*2:ℕ) w.z := by
  unfold determinant
  rw [low_words w n 0 hn (by decide), low_words w n 1 hn (by decide),
    low_words w n 2 hn (by decide)]
  norm_num [Family.model, hb, hu, mass, t0, t1, t2, s1, s2, s3, s4, s5]
  unfold right
  ring

theorem positive (hp : 2 ≤ w.a+w.b) (n : ℕ) (hn : 1 ≤ n) (hi : 0 < w.words n 1) :
    0 < determinant w n := by
  have h := (LongRow.words_support w hp n 1 hn).2.mp hi
  cases hb : w.base <;> cases hu : w.start
  · rw [base_det w n hn hb hu]
    exact middle_zero _ _ _ hp (by simp [Family.offset,hb,hu] at *; omega) w.hz
  · rw [down_det w n hn hb hu]
    exact middle_one _ _ _ hp (by simp [Family.offset,hb,hu] at *; omega) w.hz
  · rw [up_det w n hn hb hu]
    exact full_sign _ _ _ hp (by simp [Family.offset,hb,hu] at *; omega) w.hz w.hz'
  · rw [dual_det w n hn hb hu]
    exact right_sign _ _ _ hp (by simp [Family.offset,hb,hu] at *; omega) w.hz

end Patterns.Weighted.First
