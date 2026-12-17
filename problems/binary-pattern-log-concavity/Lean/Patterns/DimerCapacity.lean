import Patterns.DimerFalling

/-! At supported scores the upper entry of the binomial coefficient
is large enough even at the left endpoint. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer
local infixr:67 " ⊛ " => convolve

variable (w : Family)

def capacity (n : ℕ) := 2*w.span n-(w.model.degreeShift+1)

def rescaled (a : ℝ) (n k : ℕ) : ℝ := w.words n k / ((w.capacity n).choose k:ℝ)^a

theorem capacity_floor (n : ℕ) :
    w.model.degreeShift+1 ≤ 2*w.span n := by
  unfold span offset model
  simp only
  split_ifs <;> omega

theorem capacity_cast (n : ℕ) :
    (w.capacity n:ℝ)=2*(w.span n:ℝ)-(w.model.degreeShift+1) := by
  rw [capacity,Nat.cast_sub (w.capacity_floor _)]
  push_cast
  rfl

theorem capacity_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    w.capacity m < w.capacity n := by
  have := w.capacity_floor m
  have := w.span_lt hm hmn
  unfold capacity
  omega

theorem capacity_support (hp : 3 ≤ w.a+w.b) {n k : ℕ} (hn : 1 ≤ n)
    (hx : 0 < w.words n k) : k ≤ w.capacity n := by
  have := (LongRow.words_support w (by omega) n k hn).2.mp hx
  simp only [capacity,span,offset,model]
  split_ifs <;> omega

theorem rescaled_nn (hp : 3 ≤ w.a+w.b) (a : ℝ) (n k : ℕ) (hn : 1 ≤ n) :
    0 ≤ w.rescaled a n k :=
  div_nonneg (LongRow.words_support w (by omega) n k hn).1 (Real.rpow_nonneg (by positivity) _)

theorem rescaled_pos (hp : 3 ≤ w.a+w.b) (a : ℝ) (n k : ℕ) (hn : 1 ≤ n) :
    0 < w.rescaled a n k ↔ 0 < w.words n k := by
  constructor
  · intro h
    by_contra! he
    exact h.not_ge (div_nonpos_of_nonpos_of_nonneg he (Real.rpow_nonneg (by positivity) _))
  · intro h
    have : (0:ℝ) < (w.capacity n).choose k := by
      exact_mod_cast Nat.choose_pos (w.capacity_support hp hn h)
    exact div_pos h (Real.rpow_pos_of_pos this _)

theorem capacity_step (hp : 3 ≤ w.a+w.b) (m n k : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < w.words m k) (hy : 0 < w.words n (k+1)) :
    ((w.capacity n:ℝ)-k)*w.words n k*w.words m (k+1) <
      ((w.capacity m:ℝ)-k)*w.words m k*w.words n (k+1) := by
  have hn : 1 ≤ n := by omega
  have hu : 0 < w.words n k := by
    have ht := (LongRow.words_support w (by omega) m k hm).2.mp hx
    exact (LongRow.words_support w (by omega) n k hn).2.mpr (by omega)
  rw [Dimer.words _ _ _ hm] at hx
  rw [Dimer.words _ _ _ hn] at hu hy
  have he : k+1+w.model.rowShift=k+w.model.rowShift+1 := by omega
  rw [he] at hy
  rw [Dimer.words w n k hn,Dimer.words w m _ hm,Dimer.words w m k hm,
    Dimer.words w n (k+1) hn,he]
  rw [w.capacity_cast m,w.capacity_cast n]
  have H := tiles_falling _ _ _ _ hp w.literal_boundary (by rw [word_slots]; omega)
    hx hu hy (w.span_lt hm hmn)
  rw [word_slots] at H
  push_cast at H
  unfold span
  push_cast
  linarith only [H]

end Patterns.Weighted.Family
