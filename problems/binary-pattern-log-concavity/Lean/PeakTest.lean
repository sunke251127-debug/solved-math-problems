import Patterns.PeakWindow
import Patterns.BulkAxis

/-!
These tests apply the exact ranking and the depth estimate to the
original definitions. In particular the threshold for the second size
is larger than the threshold for the first, even at their endpoints.
-/

open Set Patterns Patterns.Density Patterns.Density.Barrier
open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.LocalAxis
open Patterns.Weighted.IntegerSearch

variable {p P K J : ℕ} {x z d U : ℝ}

example : 1187190.2024 < Barrier.critical 55 ∧ Barrier.critical 55 < 1187190.20276 :=
  ⟨Peak.bounds.1,Peak.bounds.2.1⟩

example : 1187224.0945 < Barrier.critical 56 ∧ Barrier.critical 56 < 1187224.09485 :=
  Peak.bounds.2.2

example (hp : 14 ≤ p) (ha : p ≠ 55) (hb : p ≠ 56) :
    1187300 < Barrier.critical p :=
  Peak.DepthBound.lt (Peak.others hp ha hb) hp

example (P : ℕ) : firstWeight P = Barrier.critical 55 ↔ P ≤ 55 :=
  Peak.first_iff P

example : firstWeight 56 = Barrier.critical 56 := (Peak.second_iff 56).mpr rfl

example (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z) (hu : z ≤ 1187224.0945)
    (hl : Density.profile p x z ≤ 1) : p = 55 :=
  Peak.only_first hp hx.1 hx.2 hz hu hl

example (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z) (hd : 0 ≤ d)
    (hl : (1+d)*Density.profile p x z ≤ 1) :
    1187190.2024*Real.exp (5.89*d) < z :=
  (mul_le_mul_of_nonneg_right (Peak.universal p) (Real.exp_pos _).le).trans_lt
    (Peak.depth hp le_rfl hx.1 hx.2 hz hd hl)

example : Region 1 11555 := region_one le_rfl

example (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K) (h : K ≤ 209) (hz : 0 < z) :
    reference P K z < 0.9999*bulk P z :=
  fixed_margin hp hk (by omega) hz (.inl (region_55 hu h))

example (hs : Tail 55 209 J U) (hz : z ∈ Icc 0 U) : Solves 55 209 J U z :=
  Barrier.solve (by decide) (by decide) hs (.inl (region_55 le_rfl le_rfl)) hz
