import GapWings

/-! Sharp examples. Keep one unit at the innermost noncentral
pair. Put a second group at an endpoint and any unused unit at
the centre. Reflect the endpoint group alone. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

def endUnits (n r : ℕ) := if n%2=0 then 1 else r-1
def centralUnits (n r : ℕ) := if n%2=0 then r-2 else 0
def inner (n : ℕ) := (n-1)/2

def chips (n r i j : ℕ) :=
  (if j=i then endUnits n r else 0)+(if j=inner n then 1 else 0)+
  (if j=n/2 then centralUnits n r else 0)

def witness (n r i : ℕ) := List.ofFn fun j : Fin (n+1) => chips n r i j

@[simp] theorem witness_len (n r i : ℕ) : (witness n r i).length=n+1 := by simp [witness]

theorem witness_at (p : j≤n) (r i : ℕ) : feeAt (witness n r i) j=chips n r i j := by
  unfold feeAt witness
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];omega),Option.getD_some,
    List.getElem_ofFn]

theorem witness_sum (p : i≤n) (s : 2≤r) : (witness n r i).sum=r := by
  have e : ∑ j ∈ range (n+1), feeAt (witness n r i) j=∑ j ∈ range (n+1), chips n r i j :=
    sum_congr rfl fun _ h => witness_at (Nat.le_of_lt_succ (mem_range.mp h)) _ _
  rw [← fee_total,witness_len,e]
  have x : inner n<n+1 := by unfold inner;omega
  have y : n/2<n+1 := by omega
  have z : i<n+1 := by omega
  simp [chips,sum_add_distrib,x,y,z]
  unfold endUnits centralUnits
  split <;> omega

theorem chips_left (h : 3≤n) (r : ℕ) : chips n r 0 0=endUnits n r ∧ chips n r n 0=0 := by
  have x : (0:ℕ)≠inner n := by unfold inner;omega
  have y : (0:ℕ)≠n/2 := by omega
  have z : (0:ℕ)≠n := by omega
  simp [chips,x,y,z]

theorem chips_right (h : 3≤n) (r : ℕ) : chips n r 0 n=0 ∧ chips n r n n=endUnits n r := by
  have x : n≠inner n := by unfold inner;omega
  have y : n≠n/2 := by omega
  have z : n≠0 := by omega
  simp [chips,x,y,z]

theorem witness_parallel (h : 3≤n) (r : ℕ) :
    parallel n (witness n r 0) (witness n r n) := by
  intro i p
  simp only [witness_at p,witness_at (Nat.sub_le n i)]
  by_cases z : i=0
  · subst i;rw [Nat.sub_zero]
    exact Or.inr ⟨(chips_left h r).1.trans (chips_right h r).2.symm,
      (chips_right h r).1.trans (chips_left h r).2.symm⟩
  by_cases e : i=n
  · subst i;rw [Nat.sub_self]
    exact Or.inr ⟨(chips_right h r).1.trans (chips_left h r).2.symm,
      (chips_left h r).1.trans (chips_right h r).2.symm⟩
  left
  simp [chips,z,e,show n-i≠0 by omega,show n-i≠n by omega]

theorem chips_middle (h : 2*i<n) (r : ℕ) :
    chips n r 0 i=(if i=0 then endUnits n r else 0)+(if i=inner n then 1 else 0) ∧
    chips n r n i=(if i=inner n then 1 else 0) ∧
    chips n r n (n-i)=(if i=0 then endUnits n r else 0) := by
  unfold chips centralUnits inner
  split_ifs <;> omega

end Hex.Honey.Radial