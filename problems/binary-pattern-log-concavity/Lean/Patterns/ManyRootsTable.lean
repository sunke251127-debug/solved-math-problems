import Patterns.ManyRootsCount

/-!
# Nine certified entries at length 64

The center need not fix a particular split into the two runs.
Each entry follows by kernel reduction of the integer formula.
Even the zero at score 19 and degree two is checked explicitly.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Axis Joint Space

variable {c : Center} {z : ℝ}

structure Match64 (c : Center) : Prop where
  base : c.base=false
  start : c.start=false
  width : c.p=16
  length : c.n=64
  score : c.k=18

theorem Match64.bound (h : Match64 c) {k : ℕ} (hk : 17 ≤ k) :
    atMost c k 2 := by
  apply top_bound (c:=c) (by rw [h.width]; decide)
  simp [h.length,h.width,degreeShift,rowShift,h.base] <;> omega

theorem Match64.value (h : Match64 c) {k : ℕ} (hk : 17 ≤ k) (i : ℕ) :
    coeff c k i = (entry 16 0 k 64 k i : ℝ) := by
  have hs : degreeShift c=0 := by simp [degreeShift,h.base]
  have hr : rowShift c=0 := by simp [rowShift,h.base]
  have hb : boundary c=0 := by simp [boundary,h.base,h.start]
  rw [compute (c:=c) (k:=k) (by rw [h.width]; decide) (by omega)
    (by rw [h.length,h.width]; omega) i]
  simp only [hs,hr,hb,h.width,h.length,Nat.add_zero]

theorem Match64.number (h : Match64 c) {k i y : ℕ} (hk : 17 ≤ k)
    (he : entry 16 0 k 64 k i = (y:ℤ)) : coeff c k i = (y:ℝ) := by
  rw [h.value hk,he,Int.cast_natCast]

theorem Match64.left (h : Match64 c) (hz : 0 ≤ z) :
    c.row z 17 = 1620279811079752344 + 36077582618112*z + 52080*z^2 := by
  have hb := h.bound (k:=17) (by decide)
  rw [quadratic hz hb]
  rw [h.number (k:=17) (i:=0) (y:=1620279811079752344) (by decide) (by decide)]
  rw [h.number (k:=17) (i:=1) (y:=36077582618112) (by decide) (by decide)]
  rw [h.number (k:=17) (i:=2) (y:=52080) (by decide) (by decide)] <;> norm_num

theorem Match64.middle (h : Match64 c) (hz : 0 ≤ z) :
    c.row z 18 = 1118769038951619464 + 8199450595080*z + 120*z^2 := by
  have hb := h.bound (k:=18) (by decide)
  rw [quadratic hz hb]
  rw [h.number (k:=18) (i:=0) (y:=1118769038951619464) (by decide) (by decide)]
  rw [h.number (k:=18) (i:=1) (y:=8199450595080) (by decide) (by decide)]
  rw [h.number (k:=18) (i:=2) (y:=120) (by decide) (by decide)] <;> norm_num

theorem Match64.right (h : Match64 c) (hz : 0 ≤ z) :
    c.row z 19 = 601557728853596664 + 1254033620424*z := by
  have hb := h.bound (k:=19) (by decide)
  rw [quadratic hz hb]
  rw [h.number (k:=19) (i:=0) (y:=601557728853596664) (by decide) (by decide)]
  rw [h.number (k:=19) (i:=1) (y:=1254033620424) (by decide) (by decide)]
  rw [h.number (k:=19) (i:=2) (y:=0) (by decide) (by decide)] <;> norm_num

end Patterns.Weighted.ManyRoots
