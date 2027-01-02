import Patterns.UniformLinear
import Patterns.AxisClosed

/-!
# Returning to literal words at two activities

Keep the orientation, boundary, score and pattern fixed. The same
comparison applies at score one, where the left neighbor is score zero.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Axis

variable {Z : ℝ} (w : Family Z) {z : ℝ} {c : Center}

def atZero : Family Z := {w with z := 0, hz := le_rfl, hz' := w.hz.trans w.hz'}

theorem zero_entry {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (atZero w).words n i = entry (idle w.model) (w.a+w.b) w.offset n i :=
  (atZero w).words_eq_entry n i hn

theorem words_increase {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (atZero w).words n i ≤ w.words n i := by
  rw [zero_entry w hn,w.words_eq_entry n i hn]
  exact baseline w.model _ _ _ _ _

theorem words_linear {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hp : 16*(k+3) ≤ w.a+w.b) :
    ((w.a+w.b:ℕ):ℝ)^2 * (w.words n (k-1) * w.words n (k+1) -
      (atZero w).words n (k-1) * (atZero w).words n (k+1)) ≤
      8704*((k:ℝ)+3)^4*w.z * w.words n k ^ 2 := by
  have hr : k-1+w.model.rowShift+3 ≤ k+3 := by
    simp only [Family.model]; split <;> omega
  have hs : k-1+w.model.degreeShift+3 ≤ k+3 := by
    simp only [Family.model]; split <;> omega
  have hb : w.model.boundary ≤ 1 := by simp only [Family.model]; split <;> simp
  have ha : w.offset ≤ 1 := by unfold Family.offset; split <;> omega
  have h := linear w.model hb ha hr hs hp n
  rw [show k-1+w.model.rowShift+2 = k+1+w.model.rowShift by omega,
    show k-1+w.model.rowShift+1 = k+w.model.rowShift by omega,
    show k-1+w.model.degreeShift+2 = k+1+w.model.degreeShift by omega,
    show k-1+w.model.degreeShift+1 = k+w.model.degreeShift by omega] at h
  rw [w.words_eq_entry n (k-1) hn,w.words_eq_entry n (k+1) hn,zero_entry w hn (k-1),
    zero_entry w hn (k+1),w.words_eq_entry n k hn]
  push_cast at h ⊢
  exact h

theorem product (hz : 0 ≤ z) (hp : 16*(c.k+3) ≤ c.p) :
    (c.p:ℝ)^2 * (c.row z (c.k-1) * c.row z (c.k+1) -
      c.row 0 (c.k-1) * c.row 0 (c.k+1)) ≤
      8704*((c.k:ℝ)+3)^4*z * c.row z c.k ^ 2 :=
  words_linear (c.atWeight z hz) c.hn c.hk hp

theorem increase (hz : 0 ≤ z) (c : Center) (i : ℕ) :
    c.row 0 i ≤ c.row z i := words_increase (c.atWeight z hz) c.hn i

end Patterns.Weighted.Uniform
