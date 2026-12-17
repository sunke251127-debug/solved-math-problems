import Patterns.LengthDirection
import Patterns.LengthFailure

/-! Independent examples of sharpness, finite cutoffs, descending totals
and products of unequal factors. -/

noncomputable section
namespace LengthTest
open Patterns.Length

private def short (i : ℕ) : ℝ := if i=1 ∨ i=2 then 1 else 0

private theorem reg : Kernel short := by
  refine ⟨by simp [short],fun i => by unfold short; split <;> norm_num,?_⟩
  intro i j d hij
  unfold short
  split_ifs <;> first | norm_num1; done | omega

example : normalized short 4 2 * normalized short 4 4 < normalized short 4 3^2 := by
  have h : 0 < short 1 := by norm_num [short]
  have ht : 0 < parts short (2+1) 4 := by
    simpa using reg.extend_one (by decide : 1 ≤ 2) (reg.bottom h (by decide : 1 ≤ 2))
      (by norm_num [short] : 0 < short 2)
  apply lt_of_le_of_ne (reg.ultra (by decide) (by decide))
  intro he
  have hg := (reg.ultra_equality_iff h (by decide) (by decide) ht).mp he
  have := hg 2 (by decide) (by decide)
  norm_num [short] at this

example : parts (delay unitPart 2) 2 13 = 8 ∧
    parts (delay unitPart 2) 3 13 = 15 ∧
    parts (delay unitPart 2) 4 13 = 4 := by
  rw [delay_unit (by decide) (by decide),delay_unit (by decide) (by decide),
    delay_unit (by decide) (by decide)]
  norm_num [reference,Nat.choose]

example (n s : ℕ) (hs : 1 ≤ s) (hn : s+2 ≤ n) (d : ℕ) :
    normalized unitPart (n+d+d) s * normalized unitPart n (s+2) =
      normalized unitPart (n+d) (s+1)^2 := by
  have hp : 0 < parts unitPart (s+1) (n+d) := by
    rw [unit_formula (by omega) (by omega)]
    exact_mod_cast Nat.choose_pos (show s+1-1 ≤ n+d-1 by omega)
  apply (unit_kernel.diagonal_equality_iff (by norm_num [unitPart]) hs hn hp).mpr
  intro i hi _
  simp [unitPart,show i ≠ 0 by omega]

example : Factors unitPart (Patterns.Conv.convolve short unitPart) 2 := by
  have hu : Precedes short unitPart := by
    intro i j hij
    unfold short unitPart
    split_ifs <;> first | norm_num1; done | omega
  exact (Factors.single unit_kernel reg hu).product (Factors.self unit_kernel)

example : ∀ d, UltraRows (tail short d) :=
  (kernel_iff_tails reg.zero reg.nn).mp reg

example : ¬ UltraRows (fun i => if i=1 ∨ i=3 then 1 else 0) := by
  intro h
  have ht := (four_iff (m := fun i => if i=1 ∨ i=3 then 1 else 0)
    (by norm_num) (by norm_num)).mp (h.2 _ _ (by decide) (by decide))
  norm_num at ht

example : normalized short 4 2 * normalized short 8 8 ≤ normalized short 6 5^2 :=
  reg.line (by decide : 1 ≤ 2) 3 2 (by decide) (n := 4) (by decide)

example : normalized linearPart 6 4^2 <
    normalized linearPart 3 2 * normalized linearPart 9 6 :=
  linear_failure (u := 2) (v := 3) (by decide) (by decide)

example : normalized (capped 3) 5 2^2 <
    normalized (capped 3) 3 1 * normalized (capped 3) 7 3 :=
  rising_failure 2 (by decide)

end LengthTest
