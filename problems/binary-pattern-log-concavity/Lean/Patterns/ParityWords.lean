import Patterns.ParityBase

/-! Two literal word sums, one test for the combined number of hits. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Weighted TwoRun

def hits (u : Bool) (w : List Bool) := occurrences [u,!u] (w ++ [true])

/-- The two lengths include their fixed terminal ones. -/
def pairs (u v : Bool) (n m k : ℕ) : ℝ :=
  if 1 ≤ n ∧ 1 ≤ m then sumWords (n-1) (fun w => sumWords (m-1) (fun y =>
    if hits u w + hits v y = k then 1 else 0)) else 0

private theorem sw_sum (l k : ℕ) (f : ℕ → List Bool → ℝ) :
    sumWords l (fun w => ∑ i ∈ range k, f i w) =
      ∑ i ∈ range k, sumWords l (f i) := by
  induction k with
  | zero => simp [sw_zero]
  | succ k ih => simp only [sum_range_succ,sw_add,ih]

private def dummy : Nested.Chain :=
  ⟨fun _ => 1,fun _ => 0,monotone_const,monotone_const,by decide⟩

private theorem split_count (a b k : ℕ) :
    (∑ i ∈ range (k+1), (if a=i then (1:ℝ) else 0) * (if b=k-i then 1 else 0)) =
      if a+b=k then (1:ℝ) else 0 := by
  simp only [ite_mul,zero_mul,one_mul,sum_ite_eq,mem_range]
  split_ifs <;> first | rfl | omega

theorem pairs_eq (u v : Bool) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    pairs u v n m=twoWords u v n m := by
  have h := And.intro hn hm
  rw [← literal dummy _ _ _ _ hn hm]
  obtain ⟨l,rfl⟩ : ∃ l, n=l+1 := ⟨n-1,by omega⟩
  obtain ⟨r,rfl⟩ : ∃ r, m=r+1 := ⟨m-1,by omega⟩
  funext k
  simp only [pairs,if_pos h,Nat.add_sub_cancel,← split_count,sw_sum,sw_mul,convolve,
    Nested.Chain.count,Nested.Chain.joint,Nested.Chain.extra,mark,pow_zero,add_zero,hits]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  rw [← sw_mul]
  congr 1
  funext w
  exact mul_comm _ _

end Patterns.Parity
