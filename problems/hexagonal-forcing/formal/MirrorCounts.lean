import EndCount

/-! Explicit evaluation through total charge three. The two
generating functions are (1-x)^(-c) (1-x²)^(-p) and
(1-x)^(-p-c) (1-x²)^(-p), for p pairs and c central positions. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

def halves (m : ℕ) := m/2+m%2

def fixedWords (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => m%2
  | 2 => halves m
  | _ => m%2*(m/2+1)

def meanCount (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => halves m
  | 2 => (halves m+1).choose 2+m/2
  | _ => (halves m+2).choose 3+(m/2)*halves m

theorem fixed_four (m : ℕ) :
    (packs Eq m 0).card=1 ∧
    (packs Eq m 1).card=m%2 ∧
    (packs Eq m 2).card=halves m ∧
    (packs Eq m 3).card=m%2*(m/2+1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp only [packs_zero];decide
  | one => simp only [packs_one];decide
  | more m ih _ =>
    obtain ⟨a,b,c,d⟩ := ih
    have h : (m+2)%2=m%2 := by omega
    have j : (m+2)/2=m/2+1 := by omega
    have l : halves (m+2)=halves m+1 := by unfold halves;omega
    simp only [pack_step Eq,Finset.sum_range_succ,Finset.sum_range_zero,
      show (choices Eq 0).card=1 by decide,show (choices Eq 1).card=0 by decide,
      show (choices Eq 2).card=1 by decide,show (choices Eq 3).card=0 by decide,
      Nat.reduceSub,Nat.sub_zero,zero_mul,one_mul,zero_add,add_zero,a,b,c,d,h,j,l]
    exact ⟨trivial,trivial,trivial,by ring⟩

theorem mean_four (m : ℕ) :
    (packs (·≤·) m 0).card=1 ∧
    (packs (·≤·) m 1).card=halves m ∧
    (packs (·≤·) m 2).card=(halves m+1).choose 2+m/2 ∧
    (packs (·≤·) m 3).card=(halves m+2).choose 3+(m/2)*halves m := by
  induction m using Nat.twoStepInduction with
  | zero => simp only [packs_zero];decide
  | one => simp only [packs_one];decide
  | more m ih _ =>
    obtain ⟨a,b,c,d⟩ := ih
    have j : (m+2)/2=m/2+1 := by omega
    have l : halves (m+2)=halves m+1 := by unfold halves;omega
    simp only [pack_step (·≤·),Finset.sum_range_succ,Finset.sum_range_zero,
      show (choices (·≤·) 0).card=1 by decide,show (choices (·≤·) 1).card=1 by decide,
      show (choices (·≤·) 2).card=2 by decide,show (choices (·≤·) 3).card=2 by decide,
      Nat.reduceSub,Nat.sub_zero,one_mul,zero_add,a,b,c,d,j,l]
    refine ⟨trivial,trivial,?_,?_⟩
    · rw [Nat.choose_succ_succ (halves m+1) 1,Nat.choose_one_right]
      ring
    rw [Nat.choose_succ_succ (halves m+2) 2,Nat.choose_succ_succ (halves m+1) 1,Nat.choose_one_right]
    ring

theorem fixed_count (m : ℕ) (u : r≤3) : (packs Eq m r).card=fixedWords m r := by
  obtain ⟨a,b,c,d⟩ := fixed_four m
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega with rfl|rfl|rfl|rfl <;> assumption

theorem mean_count (m : ℕ) (u : r≤3) : (packs (·≤·) m r).card=meanCount m r := by
  obtain ⟨a,b,c,d⟩ := mean_four m
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega with rfl|rfl|rfl|rfl <;> assumption

end Hex.Honey.Radial