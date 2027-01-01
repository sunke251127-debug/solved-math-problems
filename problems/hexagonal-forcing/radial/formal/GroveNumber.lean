import GroveTree

/-! Encode a multiset by evaluating the generating polynomial at a base larger than its length. Ordinary addition combines forests. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

def number (b : ℕ) (U : Multiset ℕ) := (U.map (fun j => b^j)).sum
def smaller (U : Multiset ℕ) := (U.filter (fun j => j≠0)).map (·-1)

theorem number_add (b : ℕ) (M U : Multiset ℕ) :
    number b (M+U)=number b M+number b U := by
  rw [number,Multiset.map_add,Multiset.sum_add]
  rfl

theorem number_cons (b j : ℕ) (U : Multiset ℕ) :
    number b (j ::ₘ U)=b^j+number b U := by
  rw [number,Multiset.map_cons,Multiset.sum_cons]
  rfl

theorem smaller_len (U : Multiset ℕ) : (smaller U).card≤U.card := by
  rw [smaller,Multiset.card_map]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

theorem number_step (b : ℕ) (U : Multiset ℕ) :
    number b U=U.count 0+b*number b (smaller U) := by
  induction U using Multiset.induction_on with
  | empty => simp [number,smaller]
  | @cons j U ih =>
    rw [number_cons,Multiset.count_cons,ih]
    cases j with
    | zero =>
      have y : smaller (0 ::ₘ U)=smaller U := by simp [smaller]
      rw [y,pow_zero,if_pos rfl]
      omega
    | succ j =>
      have y : smaller ((j+1) ::ₘ U)=j ::ₘ smaller U := by simp [smaller]
      rw [y,number_cons,mul_add,pow_succ',if_neg (by omega)]
      omega

theorem smaller_count (j : ℕ) (U : Multiset ℕ) :
    (smaller U).count j=U.count (j+1) := by
  have h : ∀ i ∈ (U.filter fun i => i≠0), j=i-1 ↔ j+1=i := by
    intro i f
    have t := (Multiset.mem_filter.mp f).2
    omega
  rw [smaller,mark_hit (f:=fun i => i-1) h,Multiset.count_filter_of_pos (by omega)]

theorem number_digits (r : M.card<b) (s : U.card<b) (e : number b M=number b U) :
    M.count 0=U.count 0 ∧ number b (smaller M)=number b (smaller U) := by
  have h := lt_of_le_of_lt (Multiset.count_le_card 0 _) r
  have g := lt_of_le_of_lt (Multiset.count_le_card 0 _) s
  have x : number b M%b=number b U%b := congrArg (·%b) e
  rw [number_step,number_step b U,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt g] at x
  rw [number_step,number_step b U,x] at e
  exact ⟨x,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)⟩

theorem number_inj (r : M.card<b) (s : U.card<b) (e : number b M=number b U) :
    M=U := by
  ext j
  induction j generalizing M U with
  | zero => exact (number_digits r s e).1
  | succ j ih =>
    rw [← smaller_count,← smaller_count]
    exact ih ((smaller_len _).trans_lt r) ((smaller_len _).trans_lt s) (number_digits r s e).2

end Forests
end Hex.Honey
