import Patterns.IntegerSearchField

/-!
These examples fix the quantifiers of the integer search. The uniform
count applies to every weight, including the right side of a finite
endpoint. The set of lengths may move as the weight changes.
-/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.LastShift Patterns.Weighted.IntegerSearch
open Patterns.Weighted.LocalAxis Patterns.Weighted.LongPattern
open Filter Set

variable {P K J n : ℕ} {c : Center} {z y : ℝ}

example (hz : 0 ≤ z) (hn : 1 ≤ n) (hb : c.base = true) (hs : c.start = true)
    (he : 4*c.p = n+1) : extended c z n 4 = counts c z n 4 - 1 := by
  rw [last_iv hz hn hb hs he]
  ring

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hz : 0 ≤ z)
    (hv : ColumnPass P K c z) : ¬Flat P K c z := no_flat hp hk hc hz hv

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hz : 0 ≤ z)
    (hv : ColumnPass P K c z) :
    ∀ᶠ n in atTop, 0 < counts c z n c.k → reference P K z < trial c z n :=
  strict_tail hp hk hc hz hv

example (hz : 0 ≤ z) (hc : c.fits 2 4) (hv : ColumnPass 2 4 c z)
    (he : c.k = 5) :
    (lengths c z (reference 2 4 z) ∩ Ici (Patterns.Weighted.LastShift.cutoff c)).ncard ≤ 12 := by
  have hd : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  exact (count_tail (by decide) (by decide) hc hz le_rfl hv).2.trans (by omega)

example (hz : 0 ≤ z) :
    {d : Center | d.k ≤ J ∧ optimizer 2 4 d z}.Finite :=
  (global_count (by decide) (by decide) J hz le_rfl).1

example (hb : c.base = true) (hs : c.start = true)
    (hp : c.p = 2) (hk : c.k = 5) : (picks c z).ncard ≤ 56 := by
  apply (picks_count c z).trans
  simp [Patterns.Weighted.IntegerSearch.start,Patterns.Weighted.LastShift.cutoff,Patterns.Weighted.IntegerSearch.entry,Patterns.Weighted.Joint.offset,
    rowShift,degreeShift,hb,hs,hp,hk]

example (hz : 0 ≤ z) : Patterns.Weighted.IntegerSearch.Exact 2 4 7 z z :=
  all_weights (by decide) (by decide) (by decide) hz le_rfl

example : ∃ q : ℚ, IsGLB (scores 2 4 7 35) (q:ℝ) := by
  simpa using band_rational (P:=2) (K:=4) (J:=7) (q:=35)
    (by decide) (by decide) (by decide) (by norm_num)

example (hz : 0 ≤ z) (ha : IsAlgebraic ℚ z) :
    ∃ y, IsGLB (scores 3 6 8 z) y ∧ IsAlgebraic ℚ y :=
  band_algebraic (by decide) (by decide) (by decide) hz ha

example (hz : 0 ≤ z) (h : IsLeast (tested 2 4 7 z z) y) :
    Solves 2 4 7 z z ↔ Higher 2 4 7 z y :=
  full_iff (by decide) (by decide) hz le_rfl h

example (hz : 0 ≤ z) (hu : z ≤ 35) (hc : ScoreCut 2 4 7 z) :
    Solves 2 4 7 35 z := of_cut (by decide) (by decide) hz hu hc
