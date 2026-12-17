import Patterns.LengthPower

/-! Weighted ordered decompositions into a prescribed number of
positive parts. Unweighted decompositions give equality. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def parts (m : Coeffs) : ℕ → Coeffs
  | 0 => fun n => if n=0 then 1 else 0
  | s+1 => m ⊛ parts m s

def unitPart (i : ℕ) : ℝ := if i=0 then 0 else 1

theorem parts_one (m : Coeffs) : parts m 1 = m := by
  rw [parts,comm]
  funext n
  simp [convolve,parts]

theorem parts_two (m : Coeffs) : parts m 2 = m ⊛ m := by
  rw [parts,parts_one]

theorem Kernel.factors {m : Coeffs} (hm : Kernel m) (s : ℕ) (hs : 1 ≤ s) :
    Factors m (parts m s) s := by
  induction s,hs using Nat.le_induction with
  | base => rw [parts_one]; exact Factors.self hm
  | succ s _ ih =>
    rw [parts,comm]
    exact ih.product (Factors.self hm)

theorem Kernel.parts_bound {m : Coeffs} (hm : Kernel m) {s : ℕ} (hs : 1 ≤ s)
    (n : ℕ) (hn : 0 < parts m (s+1) n) :
    (n:ℝ)/((n:ℝ)-s) ≤ ((s:ℝ)+1)*
      (1-parts m s n*parts m (s+2) n/parts m (s+1) n^2) :=
  (hm.factors s hs).power_bound hm n hn

theorem unit_kernel : Kernel unitPart := by
  refine ⟨rfl,fun i => by simp [unitPart]; split <;> norm_num,?_⟩
  intro i j d hij
  unfold unitPart
  split_ifs <;> first | norm_num1; done | omega

theorem unit_step (f : Coeffs) (n : ℕ) :
    (unitPart ⊛ f) (n+1) = (unitPart ⊛ f) n + f n := by
  rw [comm]
  unfold convolve
  rw [sum_range_succ _ (n+1),sum_range_succ _ n,sum_range_succ _ n]
  have ht : ∀ i ∈ range n, f i*unitPart (n+1-i) = f i*unitPart (n-i) := by
    intro i hi
    have := mem_range.mp hi
    simp [unitPart,show n+1-i ≠ 0 by omega,show n-i ≠ 0 by omega]
  rw [sum_congr rfl ht]
  simp [unitPart]

theorem unit_choose (s n : ℕ) :
    parts unitPart (s+1) (n+1) = (n.choose s:ℝ) := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => simp [parts_one,unitPart]
    | succ s =>
      rw [parts,unit_step,(unit_kernel.factors _ (Nat.succ_pos s)).reg.zero,
        (unit_kernel.product (unit_kernel.factors _ (Nat.succ_pos s)).reg).zero]
      simp
  | succ n ih =>
    cases s with
    | zero => simp [parts_one,unitPart]
    | succ s =>
      rw [parts,unit_step,← parts,ih,ih,Nat.choose_succ_succ,Nat.cast_add,add_comm]

end Patterns.Length
