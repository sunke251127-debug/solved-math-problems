import Patterns.FourCompare
import Patterns.WeightedFamily

/-! Identify the twelve literal weighted distributions with the four
boundary choices of the delay model. Guard the zero column explicitly. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset

variable (w : Family)

def fourLaw : Four.Law := ⟨decide (w.base ≠ w.start),w.z,w.hz,w.hz'⟩

theorem four_boundary : w.model.boundary=(w.fourLaw.e.toNat:ℝ) := by
  cases hb : w.base <;> cases hs : w.start <;> simp [model,fourLaw,hb,hs]

theorem four_mass (hp : w.a+w.b=2) (r : ℕ) : mass w.model r=w.fourLaw.total r := by
  have hm : w.model.p=2 := by simp [model,← Nat.cast_add,hp]
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [mass]
    | 1 => rw [mass,hm,four_boundary,Four.Law.total_one]
    | j+2 =>
      rw [mass,ih j (by omega),ih (j+1) (by omega),hm,Four.Law.total_step]
      rfl

private theorem value_four (n s r a : ℕ) :
    row w.model 2 s n r a=w.fourLaw.value r (fun i => shifted n s (a+i)) := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => simp [row,Four.Law.value_zero]
    | 1 =>
      rw [row,w.four_boundary,Four.Law.value_one]
      simp [sum_range_succ]
    | j+2 =>
      rw [row,Four.Law.value_step]
      have h1 : Four.Law.up (fun i => shifted n s (a+i)) 1=(fun i => shifted n s (a+1+i)) := by
        ext i; simp [Four.Law.up,show a+(i+1)=a+1+i by omega]
      have h2 : Four.Law.up (fun i => shifted n s (a+i)) 2=(fun i => shifted n s (a+2+i)) := by
        ext i; simp [Four.Law.up,show a+(i+2)=a+2+i by omega]
      rw [h1,h2]
      simp only [sum_range_succ,sum_range_zero,zero_add,add_zero,
        ih j (by omega),ih (j+1) (by omega)]
      rfl

theorem weighted_four_count (hp : w.a+w.b=2) (n k : ℕ) (hn : 1 ≤ n)
    (hs : 1 ≤ k+w.model.degreeShift ∨ 2*(k+w.model.rowShift) ≤ n-w.offset) :
    w.words n k=w.fourLaw.entry (n-w.offset) (k+w.model.rowShift) (k+w.model.degreeShift) := by
  have ho : w.offset ≤ n := by unfold offset; split <;> omega
  rw [w.words_eq_entry _ _ hn,entry,row_shift,if_pos ho,hp,value_four,Four.Law.entry,
    Four.Law.value,Four.Law.value]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  by_cases h : i ≤ n-w.offset
  · simp [shifted,EdgePath.Law.test,h]
  simp [shifted,EdgePath.Law.test,h,Nat.choose_eq_zero_of_lt
    (show n-w.offset-i < k+w.model.degreeShift by omega)]

theorem four_shape (k : ℕ) (hk : 1 ≤ k) :
    let j := k+w.model.rowShift-w.fourLaw.e.toNat
    j ≤ k+w.model.degreeShift ∧ k+w.model.degreeShift ≤ j+1 := by
  cases hb : w.base <;> cases hs : w.start <;>
    simp [model,fourLaw,hb,hs]
  omega

end Patterns.Weighted.Family
