import Patterns.AvoidTracks
import Mathlib.Tactic.IntervalCases

/-! The products L²x^p and (LU)² are compared at the level of their
coefficients. The two unrestricted factors make the second row convex. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def domino (p : ℕ) := delay (unitPart ⊛ unitPart) p

theorem free_pair (n : ℕ) : (unitPart ⊛ unitPart) n=((n-1:ℕ):ℝ) := by
  cases n with
  | zero => rw [(unit_kernel.product unit_kernel).zero]; simp
  | succ n =>
    rw [← parts_two,unit_choose,Nat.choose_one_right,Nat.add_sub_cancel]

theorem domino_at (p n : ℕ) : domino p n=((n-p-1:ℕ):ℝ) := by
  rw [domino,delay,free_pair]

theorem domino_nn (p n : ℕ) : 0 ≤ domino p n := by rw [domino_at]; positivity

def cappedPair (p : ℕ) := capped p ⊛ capped p
def partialPair (p : ℕ) := unitPart ⊛ cappedPair p

theorem pair_step (p n : ℕ) :
    (step p ⊛ step p) (n+1)=(step p ⊛ step p) n+partialPair p n := by
  have he : step p ⊛ step p = unitPart ⊛ partialPair p := by
    unfold step partialPair cappedPair
    rw [Length.comm (capped p) unitPart,Length.assoc,Length.swap (capped p)]
  rw [he,unit_step]

theorem partial_mono (p : ℕ) : Monotone (partialPair p) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [partialPair,unit_step]
  exact le_add_of_nonneg_right (convolve_nn (capped_kernel p).nn (capped_kernel p).nn i)

theorem capped_pair_at (p : ℕ) (hp : 1 ≤ p) :
    cappedPair p (p+2)=((p-1:ℕ):ℝ) := by
  unfold cappedPair convolve
  have ht (i : ℕ) : capped p i*capped p (p+2-i)=if i ∈ Icc 2 p then 1 else 0 := by
    simp only [capped,mem_Icc]
    split_ifs <;> first | norm_num1; done | omega
  simp_rw [ht]
  rw [← sum_filter,show (range (p+2+1)).filter (· ∈ Icc 2 p)=Icc 2 p by
    ext i; simp; omega]
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp [show p+1-2=p-1 by omega]

theorem pair_low (p n : ℕ) (hn : n ≤ p+3) :
    (step p ⊛ step p) n=parts unitPart 4 n := by
  have he : parts unitPart 4 = (unitPart ⊛ unitPart) ⊛ (unitPart ⊛ unitPart) := by
    rw [Length.assoc,parts,show (3:ℕ)=2+1 by rfl,parts,parts_two]
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [free_pair,free_pair]
  rw [mem_range] at hi
  have hle (t : ℕ) (h : t ≤ p+1) : step p t=((t-1:ℕ):ℝ) := by
    cases t with
    | zero => simp [(step_kernel p).zero]
    | succ t => rw [step_value,min_eq_left (by omega),Nat.add_sub_cancel]
  rcases lt_or_ge i 2 with h|h
  · interval_cases i <;> simp [(step_kernel p).zero,step_value]
  rcases lt_or_ge (n-i) 2 with h'|h'
  · interval_cases n-i <;> simp [(step_kernel p).zero,step_value]
  rw [hle i (by omega),hle _ (by omega)]

end Patterns.Weighted.Dimer
