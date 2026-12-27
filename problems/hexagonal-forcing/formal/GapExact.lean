import GapMarks
import GapCompare

/-! Every admissible order attains the lower bound with equality. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

theorem marked_diff (h : 3≤n) (r : ℕ) (p : 2*i<n) :
    leftDiff n (witness n r 0) (witness n r n) i=
      (if i=0 then amount (endUnits n r) else 0) ∧
    rightDiff n (witness n r 0) (witness n r n) i=(if i=inner n then 4 else 0) := by
  obtain ⟨a,b,c⟩ := chips_middle p r
  simp only [leftDiff,rightDiff,Pi.sub_apply,code,rev,witness_at (by omega : i≤n),
    witness_at (Nat.sub_le n i),a,b,c]
  by_cases t : i=0
  · have z : i≠inner n := by unfold inner;omega
    simp only [if_pos t,if_neg z,add_zero,show amount 0=0 from rfl,sub_zero,sub_self,and_self]
  simp only [if_neg t,zero_add,sub_self]
  by_cases e : i=inner n <;> simp [e,amount]

theorem marked_wings (h : 3≤n) (p : 2≤r) (q : r≤3) :
    wing n (leftDiff n (witness n r 0) (witness n r n))={0} ∧
    wing n (rightDiff n (witness n r 0) (witness n r n))={inner n} := by
  have t : amount (endUnits n r)≠0 := by
    rcases show endUnits n r=1 ∨ endUnits n r=2 by unfold endUnits;split <;> omega with z|z <;>
      rw [z] <;> decide
  constructor
  · ext i
    rw [in_wing,mem_singleton]
    by_cases a : 2*i<n
    · rw [(marked_diff h r a).1]
      split <;> omega
    omega
  ext i
  rw [in_wing,mem_singleton]
  by_cases a : 2*i<n
  · rw [(marked_diff h r a).2]
    split <;> omega
  unfold inner
  omega

theorem exact_impact (h : 3≤n) : impact n 0 (inner n)=if n%2=0 then 26 else 1 := by
  rw [impact,min_eq_left (Nat.zero_le _),max_eq_right (Nat.zero_le _),show U 0=1 from rfl]
  unfold inner
  split
  · rw [show n-2*((n-1)/2)=2 by omega]
    decide
  rw [show n-2*((n-1)/2)=1 by omega]
  decide

theorem exact_charge (h : 3≤n) (p : 2≤r) (q : r≤3) :
    halfScore n (code (witness n r n))-halfScore n (code (witness n r 0))=leastGap n r := by
  have v := witness_parallel h r
  have s := witness_sum (Nat.zero_le n) p
  have t := witness_sum (le_refl n) p
  obtain ⟨a,b⟩ := fold_skew ((parallel_fold n (s.le.trans q) (t.le.trans q)).mp v)
  have z := half_change a b
  change _=contrast n (leftDiff n (witness n r 0) (witness n r n))
    (rightDiff n (witness n r 0) (witness n r n)) at z
  obtain ⟨c,d⟩ := marked_wings h p q
  rw [← neg_sub, z, contrast,c,d,sum_singleton,sum_singleton,neg_neg,
    (marked_diff h r (by omega : 2*0<n)).1,(marked_diff h r
      (by unfold inner;omega : 2*inner n<n)).2,if_pos rfl,if_pos rfl,exact_impact h]
  unfold leastGap endUnits
  rcases show r=2 ∨ r=3 by omega with rfl|rfl <;> split <;> decide

end Hex.Honey.Radial