import Patterns.ScoreThreeRows
import Patterns.FiniteAxisFib

/-!
# Comparison to the first odd column

Cutoff one never imposes a finite first-order cap. In the three
exceptional columns, a direct comparison with O₁ replaces the
quartic restriction used at cutoffs two and three.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open First FiniteAxis SingleScore ScoreTwo Axis Low

def simple (p z a b c : ℝ) := (5*p^2+2*z)*b^2 - 6*p^2*a*c

def plainIII (p n x y v w z : ℝ) :=
  simple p z (pair n x y z) (trip n x y v z) (quart n x y v w z)

def plainIV (p n x y v w z : ℝ) :=
  simple p z (pairUp n x y z) (tripUp n x y v z) (quartUp n x y v w z)

variable {x z : ℝ}

theorem plain_III (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < plainIII 1 (6+x) (5+x) (4+x) (3+x) (2+x) z := by
  unfold plainIII simple pair trip quart b8 b7 b6 b2 b4 b5
  ring_nf
  positivity

theorem plain_IV (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < plainIV 1 (7+x) (6+x) (5+x) (4+x) (3+x) z := by
  unfold plainIV simple pairUp tripUp quartUp b9 b8 b7 b6 b3 b5
  ring_nf
  positivity

theorem plain_IV_two (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < plainIV 2 (9+x) (7+x) (5+x) (3+x) (1+x) z := by
  unfold plainIV simple pairUp tripUp quartUp b9 b8 b7 b6 b3 b5
  ring_nf
  positivity

variable {Z : ℝ} (w : Family Z) {P K p : ℕ}

def compareFirst (p n : ℕ) :=
  simple p w.z (w.words n 2) (w.words n 3) (w.words n 4)

theorem first_III (P n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) (hu : w.start = false) :
    compareFirst w P n =
      let p := w.a+w.b
      let N := n
      plainIII P N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) (N-4*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [compareFirst,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,ht,hz,s2,s3,s4,s5,s6,s7,s8,s9,
    plainIII,pair,trip,quart]

theorem first_IV (P n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = true) :
    compareFirst w P n =
      let p := w.a+w.b
      let N := n
      plainIV P N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) (N-4*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [compareFirst,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,ht,hz,s2,s3,s4,s5,s6,s7,s8,s9,
    plainIV,pairUp,tripUp,quartUp]

theorem first_gap (hp : 1 ≤ P) (hl : P ≤ p)
    (n : ℕ) (hi : 0 < w.words n 3) (h : 0 < compareFirst w p n) :
    reference P 1 w.z < w.gap false n 3 := by
  apply (le_odd hp le_rfl w.hz hl le_rfl (by decide)).trans_lt
  have hh : (0:ℝ) < p := by exact_mod_cast hp.trans hl
  unfold compareFirst simple at h
  norm_num [Family.gap,oddGap,Switch.loss,Switch.pol,scale]
  field_simp
  linarith only [h]

theorem third_gap (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : P ≤ p) (hr : K ≤ 3)
    (n : ℕ) (hi : 0 < w.words n 3) (h : 0 < comparison w p n) :
    reference P K w.z < w.gap false n 3 := by
  apply (le_odd hp hk w.hz hl hr (by decide)).trans_lt
  have hh : (0:ℝ) < p := by exact_mod_cast hp.trans hl
  have hz := w.hz
  unfold comparison difference at h
  rw [oddGap,IntPoly.loss_eq (hp.trans hl)]
  have hf : IntPoly.value w.z (IntPoly.fib p 3) = (p:ℝ)^3+2*p*w.z := by
    norm_num [IntPoly.fib,IntPoly.add,IntPoly.times,IntPoly.value]
    ring
  rw [hf]
  norm_num [Family.gap,scale]
  field_simp
  linarith only [h]

end Patterns.Weighted.ScoreThree
