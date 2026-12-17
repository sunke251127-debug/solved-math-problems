import Patterns.StripWindow
import Patterns.RunFamily
import Patterns.DimerWords

/-! Convert the literal counts at the three scores to a single
window. This step retains the endpoint where the higher neighbour is zero. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer Strip

variable (w : Family)

def delayIndex (k : ℕ) := k+w.model.rowShift-w.offset

theorem window_shape (k : ℕ) (hk : 2 ≤ k) :
    w.offset ≤ 1 ∧
    w.delayIndex k+w.offset=k+w.model.rowShift ∧
    w.delayIndex k ≤ k+w.model.degreeShift ∧
    k+w.model.degreeShift ≤ w.delayIndex k+1 ∧
    k+w.model.degreeShift+w.delayIndex k+w.offset=2*k+(if w.base then 1 else 0) := by
  cases hb : w.base <;> cases hs : w.start <;>
    simp [delayIndex,model,offset,hb,hs] <;> omega

def window (hp : 3 ≤ w.a+w.b) (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (h : n < w.longStart k) (hy : 0 < w.words n (k+1)) : Window where
  m := w.model
  p := w.a+w.b
  e := w.offset
  j := w.delayIndex k
  s := k+w.model.degreeShift
  n := n-w.offset
  hp := hp
  he := (w.window_shape k hk).1
  width := by simp [model]
  edge := by simp [model,offset]
  hs := by omega
  low := (w.window_shape k hk).2.2.1
  high := (w.window_shape k hk).2.2.2.1
  hr := by have := w.window_shape k hk; omega
  enough := by
    have := (LongRow.words_support w (by omega) n (k+1) hn).2.mp hy
    have := w.window_shape k hk
    omega
  short := by
    have := (w.window_shape k hk).1
    unfold longStart at h
    omega

private theorem literal_row (n k : ℕ) (hn : 1 ≤ n) :
    row w.model (w.a+w.b) (k+w.model.degreeShift) (n-w.offset) (k+w.model.rowShift) 0=
      w.words n k := by
  have ho : w.offset ≤ n := by unfold offset; split <;> omega
  rw [w.words_eq_entry n k hn,entry,row_shift _ _ _ _ _ w.offset,if_pos ho]

def StrictAt (n k : ℕ) :=
    mass w.model (k+w.model.rowShift)^2 * (((k+w.model.degreeShift:ℕ):ℝ)+1) *
        (w.words n (k-1) * w.words n (k+1)) <
    ((k+w.model.degreeShift:ℕ):ℝ) * mass w.model (k-1+w.model.rowShift) *
      mass w.model (k+1+w.model.rowShift) * w.words n k ^ 2

theorem window_target (hp : 3 ≤ w.a+w.b) (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (h : n < w.longStart k) (hy : 0 < w.words n (k+1))
    (ht : (w.window hp n k hn hk h hy).target) : w.StrictAt n k := by
  let W := w.window hp n k hn hk h hy
  have hr : W.r=k+w.model.rowShift := (w.window_shape k hk).2.1
  have hs : W.s=k+w.model.degreeShift := rfl
  change W.target at ht
  rw [Window.target,W.B_prev,W.B_next,W.B_at,Window.C,Window.S,Window.R,Window.R,Window.R,
    hr,hs,show k+w.model.rowShift-1=k-1+w.model.rowShift by omega,
    show k+w.model.rowShift+1=k+1+w.model.rowShift by omega,
    show k+w.model.degreeShift-1=k-1+w.model.degreeShift by omega,
    show k+w.model.degreeShift+1=k+1+w.model.degreeShift by omega] at ht
  unfold StrictAt
  rw [← literal_row w n _ hn,← literal_row w n _ hn,← literal_row w n _ hn]
  rw [← mul_assoc (↑(k+w.model.degreeShift):ℝ)] at ht
  exact ht

end Patterns.Weighted.Family
