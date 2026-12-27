import TwoRecurrences
import FifthFactor
import WaveTerm
import Mathlib.Algebra.BigOperators.Intervals

/-! The same fixed quintic occurs at every position and length.
All the identities include zero and are valid over any commutative ring. -/
namespace Hex.Honey.Charge
variable {R : Type} [CommRing R]


theorem wave_end (l : ℕ) (z : R) :
    moved (l+1) 0 z-moved l 1 z=wave z l*strike z := by
  induction l using Nat.twoStepInduction with
  | zero => rw [signed_end,after,end_zero,wave_zero,one_mul]
  | one => rw [signed_end,after,after,end_one,wave_one]
  | more n a b =>
    rw [show n+2+1=n+1+2 by omega,moved_left (n+1),moved_left n 1,
      eq_sub_of_add_eq (wave_next z n)]
    calc
      _ = traceK z*(moved (n+1+1) 0 z-moved (n+1) 1 z) -
        detK z*(moved (n+1) 0 z-moved n 1 z) := by ring
      _ = _ := by rw [a,b];ring

theorem crossing_factor (l r : ℕ) (z : R) :
    moved (l+r+1) r z-moved (l+r) (r+1) z=
      detK z^r*wave z l*(32*(z-1)*(1+z)^6*quintic z) := by
  rw [migrate,wave_end,← mul_assoc,strike]

def profileAt (n i : ℕ) (z : R) := z^(4*n+4)*moved (n-1-i) i z

def scaleAt (n i : ℕ) (z : R) :=
  z^(4*n+4)*detK z^i*wave z (n-2-2*i)*32*(1+z)^6

theorem profile_step {n i : ℕ} (h : i+1≤n/2) (z : R) :
    profileAt n i z-profileAt n (i+1) z=
      scaleAt n i z*((z-1)*quintic z) := by
  unfold profileAt scaleAt
  rw [← mul_sub,← show n-2-2*i+i+1=n-1-i by omega,
    ← show n-2-2*i+i=n-1-(i+1) by omega,crossing_factor]
  ring

def weightBetween (n i j : ℕ) (z : R) :=
  ∑ t ∈ Finset.Ico i j, scaleAt n t z

theorem profile_difference {n i j : ℕ} (g : i≤j) (h : j≤n/2) (z : R) :
    profileAt n i z-profileAt n j z=
      weightBetween n i j z*((z-1)*quintic z) := by
  unfold weightBetween
  induction j,g using Nat.le_induction with
  | base => simp
  | succ j u ih =>
    rw [Finset.sum_Ico_succ_top u,add_mul,← profile_step h,← ih (by omega)]
    ring

end Hex.Honey.Charge
