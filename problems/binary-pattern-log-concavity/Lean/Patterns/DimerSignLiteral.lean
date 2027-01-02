import Patterns.DimerSignFrame
import Patterns.DimerSignRows
import Patterns.DimerSignPolynomial
import Patterns.ExcessParameter

/-!
# The frame of a literal center

Every orientation supplies one of the admissible shifts.
The conversion uses the original integer excess. The proof of
the size equation uses that this excess is at least three.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Axis Joint

variable {c : Center} {z : ℝ}

theorem literal_degree (c : Center) : 1 ≤ Excess.S c c.k := by
  have := c.hk
  unfold Excess.S
  omega

def frame (c : Center) (hm : 3 ≤ Excess.excess c) : Frame where
  n := c.n
  k := c.k
  r := Excess.R c c.k
  s := Excess.S c c.k - 1
  e := offset c
  m := Excess.excess c
  hk := c.hk
  hm := hm
  row := by
    unfold Excess.R rowShift
    split <;> omega
  degree := by
    have := c.hk
    unfold Excess.S degreeShift
    split <;> omega
  edge := by
    have := c.hk
    cases hb : c.base <;> cases hs : c.start <;>
      simp [Excess.S,degreeShift,offset,hb,hs] <;> omega
  size := by
    rw [Nat.sub_add_cancel (literal_degree c)]
    exact Excess.at_excess hm rfl

theorem central_degree (hm : 3 ≤ Excess.excess c) :
    (frame c hm).s+1 = Excess.S c c.k := Nat.sub_add_cancel (literal_degree c)

theorem middle_row (hp : c.p=1) (hz : 0 ≤ z) (hm : 3 ≤ Excess.excess c) :
    c.row z c.k = (frame c hm).value z := by
  rw [Frame.value,Frame.mid,central_degree,
    literal_row hp hz (t := (frame c hm).r) (Nat.le_succ (Excess.R c c.k))]
  rfl

theorem left_row (hp : c.p=1) (hz : 0 ≤ z) (hm : 3 ≤ Excess.excess c) :
    c.row z (c.k-1) = (frame c hm).lo z := by
  have hk := c.hk
  have hs : Excess.S c (c.k-1) = (frame c hm).s := by
    change Excess.S c (c.k-1) = Excess.S c c.k - 1
    unfold Excess.S
    omega
  have hr : (Excess.R c (c.k-1):ℤ) = ((frame c hm).r:ℤ)-1 := by
    change (Excess.R c (c.k-1):ℤ) = (Excess.R c c.k:ℤ)-1
    unfold Excess.R
    omega
  rw [literal_row hp hz (t := (frame c hm).r) (by omega),hs,hr]
  rfl

theorem right_row (hp : c.p=1) (hz : 0 ≤ z) (hm : 3 ≤ Excess.excess c) :
    c.row z (c.k+1) = (frame c hm).hi z := by
  have hs : Excess.S c (c.k+1) = (frame c hm).s+2 := by
    have hd := central_degree hm
    unfold Excess.S at hd ⊢
    omega
  have hr : (Excess.R c (c.k+1):ℤ) = ((frame c hm).r:ℤ)+1 := by
    change (Excess.R c (c.k+1):ℤ) = (Excess.R c c.k:ℤ)+1
    unfold Excess.R
    omega
  rw [literal_row hp hz (t := (frame c hm).r) (by omega),hs,hr]
  rfl

theorem literal_det (hp : c.p=1) (hz : 0 ≤ z) (hm : 3 ≤ Excess.excess c) :
    c.row z c.k ^ 2 - c.row z (c.k-1)*c.row z (c.k+1) =
      evaluate (Excess.R c c.k) (frame c hm).coefficient z := by
  rw [middle_row hp hz hm,left_row hp hz hm,right_row hp hz hm]
  exact (frame c hm).polynomial z

end Patterns.Weighted.DimerSign
