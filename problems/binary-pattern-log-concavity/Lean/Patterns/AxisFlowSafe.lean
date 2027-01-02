import Patterns.AxisFlowFactors

/-!
# The two bounds for every orientation

On a strip of middle degree zero only one neighbor
can vary. Both estimates on the coefficient of that
neighbor hold without comparing the odd score to p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Recovery

variable {c : Center} {v : ℕ}

theorem safe_two (h : Space.Strip c 0 v) (hk : c.k=2) :
    Safe c.k (Space.left c 0 v) c.p (c.p-4+v) (Recovery.total c) := by
  have hs := h.slots
  have hr := (shifts c).1
  have hw := h.wide
  have hb := h.room
  have hh : rowShift c = 1 := by omega
  rw [left_one hk.ge h.side hh,(row_one hh).2.2,hk]
  have hv := h.side
  rcases (by omega : v=0 ∨ v=1) with rfl|rfl
  · rw [if_pos rfl,show 2-2=0 by decide]
    have hu : 0 < Recovery.mass 5 (c.p-4+0) :=
      Nat.mul_pos (by decide) (ways_pos _ _)
    simp only [Safe,cost,mul_zero,zero_mul]
    exact ⟨Nat.mul_pos (by decide) hu,Nat.mul_pos (by decide) hu⟩
  rw [if_neg (by decide),show line 2+(2-1)=1 by decide]
  have hu : Safe 2 1 (c.p-4+1+3) (c.p-4+1) 5 := by
    refine ⟨?_,extra_two hb⟩
    simpa only [cost,Nat.mul_one,Nat.mul_assoc] using two hb
  rwa [show c.p-4+1+3=c.p by omega] at hu

theorem safe (h : Space.Strip c 0 v) (hp : 8 ≤ c.p) :
    Safe c.k (Space.left c 0 v) c.p (c.p-4+v) (Recovery.total c) := by
  have hs := h.slots
  have hr := (shifts c).1
  have ht := total_cases c
  have hv := h.side
  rcases (by omega : c.k=2 ∨ 3 ≤ c.k) with he|hk
  · exact safe_two h he
  rcases (by omega : v=0 ∨ v=1) with rfl|rfl
  · rcases (by omega : c.p=8 ∨ 5 ≤ c.p-4+0) with he|hb
    · rw [he]
      exact four hk ht (left_first hk)
    have hu := longer hk ht hb (left_first hk)
    rwa [show c.p-4+0+4=c.p by omega] at hu
  have hb : 5 ≤ c.p-4+1 := by omega
  have hu : Safe c.k (allowance c.k (Recovery.total c)) (c.p-4+1+3)
      (c.p-4+1) (Recovery.total c) :=
    ⟨trial_limit hk hb ht,extra_limit hk hb ht⟩
  rw [show c.p-4+1+3=c.p by omega] at hu
  exact hu.transfer (Nat.mul_le_mul_right _ (left_second hk))

end Patterns.Weighted.AxisFlow
