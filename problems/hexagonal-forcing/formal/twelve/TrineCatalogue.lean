import TrineProjection

/-! Exact list sizes, without assuming an enumeration up to any
fixed area. The thresholds come from the residue classes of k. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k v n q : ℕ}

abbrev JunctionData := ℕ × ℕ × ℕ

def modeCount (k : ℕ) :=
  if k%4=1 ∧ 9≤k then (if k=9 then 2 else 3)
  else if k%4=2 ∧ 10≤k then (if k=10 then 5 else if k=14 then 8 else 9)
  else 1

def modeList (k : ℕ) : List JunctionData :=
  if k%4=1 ∧ 9≤k then
    (0,0,0)::(1,0,2)::(if k=9 then [] else [(1,0,5)])
  else if k%4=2 ∧ 10≤k then
    (0,0,0)::(1,0,2)::(1,1,2)::(1,0,4)::(1,0,7)::
    (if k=10 then [] else (1,0,5)::(1,1,5)::(2,0,2)::(if k=14 then [] else [(2,0,4)]))
  else [(0,0,0)]

theorem mode_listed :
    (v,n,q) ∈ modeList k ↔ JunctionRule k v n q := by
  unfold modeList JunctionRule
  have small : n≤1 ↔ n=0 ∨ n=1 := by omega
  rw [small]
  have cases' : (k%4=1 ∧ 9≤k) ∨ (k%4=2 ∧ 10≤k) ∨
      (¬(k%4=1 ∧ 9≤k) ∧ ¬(k%4=2 ∧ 10≤k)) := by omega
  rcases cases' with ⟨r,x⟩|⟨r,x⟩|⟨r,x⟩
  · by_cases t : k=9
    · subst k
      simp
    have h : 13≤k := by omega
    simp [r,x,t,h,and_or_left,or_and_right]
  · by_cases t : k=10
    · subst k
      simp [and_or_left,or_and_right,and_left_comm,and_comm,or_assoc,or_comm]
    have h : 14≤k := by omega
    by_cases g : k=14
    · subst k
      simp [and_or_left,or_and_right,and_left_comm,and_comm,or_assoc,or_left_comm,or_comm]
    have u : 18≤k := by omega
    simp [r,x,t,h,g,u,and_or_left,or_and_right,and_left_comm,and_comm,or_assoc,or_left_comm,or_comm]
  rw [if_neg r,if_neg x]
  have m : ¬(k%4=1 ∧ ((q=2 ∧ 9≤k) ∨ (q=5 ∧ 13≤k))) := by omega
  have p : ¬(k%4=2 ∧
      (((q=2 ∧ 10≤k) ∨ (q=5 ∧ 14≤k)) ∧ (n=0 ∨ n=1) ∨
        ((q=4 ∨ q=7) ∧ 10≤k ∧ n=0))) := by omega
  have s : ¬(k%4=2 ∧ ((q=2 ∧ 14≤k) ∨ (q=4 ∧ 18≤k))) := by omega
  simp [m,p,s]

theorem mode_list_count (k : ℕ) : (modeList k).toFinset.card=modeCount k := by
  unfold modeList modeCount
  split_ifs <;> decide +kernel

theorem mode_period (h : 15≤k) :
    JunctionRule (k+4) v n q ↔ JunctionRule k v n q := by
  have y : modeList (k+4)=modeList k := by
    unfold modeList
    split_ifs <;> first | rfl | omega
  rw [← mode_listed,← mode_listed,y]

theorem last_mode_change : ¬JunctionRule 14 2 0 4 ∧ JunctionRule 18 2 0 4 := by
  unfold JunctionRule
  decide

theorem mode_count_period (h : 15≤k) : modeCount (k+4)=modeCount k := by
  rw [← mode_list_count,← mode_list_count]
  congr 1
  ext ⟨v,n,q⟩
  rw [List.mem_toFinset,List.mem_toFinset,mode_listed,mode_listed]
  exact mode_period h

theorem mode_count_bound (k : ℕ) : 1≤modeCount k ∧ modeCount k≤9 ∧
    (modeCount k=9 ↔ k%4=2 ∧ 18≤k) := by
  unfold modeCount
  split_ifs <;> omega

theorem large_mode_iff (k : ℕ) : JunctionRule k 2 0 4 ↔ k%4=2 ∧ 18≤k := by
  simp [JunctionRule]

theorem mode_period_iff {s p : ℕ} (hp : 0<p) :
    (∀ k, s≤k → ∀ v n q, JunctionRule (k+p) v n q ↔ JunctionRule k v n q) ↔
    15≤s ∧ p%4=0 := by
  constructor
  · intro e
    have t (k) (h : s≤k) := (large_mode_iff (k+p)).symm.trans
      ((e k h 2 0 4).trans (large_mode_iff k))
    have r := t (4*s+18) (by omega)
    have u : p%4=0 := by omega
    refine ⟨?_,u⟩
    by_contra! a
    have := t 14 (by omega)
    omega
  rintro ⟨h,m⟩ k b v n q
  have z (j : ℕ) : JunctionRule (k+4*j) v n q ↔ JunctionRule k v n q := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (mode_period (by omega)).trans ih
  have e : k+p=k+4*(p/4) := by omega
  rw [e]
  exact z _

end Hex.Honey
