import Patterns.AxisFlowPenalty

/-!
# A small table at the first possible boundary contribution

At length c+5 both prefix sums require at most three shifts
of a binomial. Integer arithmetic is sufficient at that
length. Likelihood-ratio order will cover every later length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p c : ℕ}

def tip (p c n : ℕ) :=
  (∑ i ∈ range p, (n-1-i-1).choose (c+1)) + (n-1).choose (c+1)

def baseTip (p c : ℕ) := ∑ i ∈ range p, tip p c (c+5-1-i)

theorem two_legs (c n : ℕ) : parts unitPart (c+2) n = ((n-1).choose (c+1):ℝ) := by
  cases n with
  | zero => simp [(free_leg (c+1)).2.zero]
  | succ n => rw [unit_choose,Nat.add_sub_cancel]

theorem tip_eq (hb : m.boundary=1) (p c n : ℕ) :
    (unitPart ⊛ tiles m p c 1) n = (tip p c n:ℝ) := by
  have he : unitPart ⊛ tiles m p c 1 =
      capped p ⊛ parts unitPart (c+2) + parts unitPart (c+2) := by
    rw [tiles,Avoid.edge,hb,one_smul,Length.add_left,Length.add_right,step,Length.assoc,
      Length.swap unitPart (capped p)]
    rfl
  rw [he,Pi.add_apply,bounded_sum p _ (free_leg (c+1)).2.zero,tip]
  simp only [two_legs,Nat.cast_add,Nat.cast_sum]

theorem base_eq (hb : m.boundary=1) (p c : ℕ) :
    ordinary m p c 1 (c+5) = (baseTip p c:ℝ) := by
  have he : (unitPart ⊛ tiles m p c 1) 0 = 0 := by simp [convolve,unit_kernel.zero]
  rw [ordinary,step,Length.assoc,bounded_sum p _ he,baseTip,Nat.cast_sum]
  exact sum_congr rfl fun i _ => tip_eq hb p c _

theorem tip_table (hp : p=2 ∨ p=3) (hl : 2 ≤ c) (hu : c ≤ 5) :
    0 < baseTip p c ∧
      10*tip p c (c+5) ≤ (if c ≤ 3 then 21 else 30)*baseTip p c := by
  rcases hp with rfl|rfl <;> interval_cases c <;> decide

end Patterns.Weighted.AxisFlow
