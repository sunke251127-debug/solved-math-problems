import TripleSharp
import Mathlib.Tactic.LinearCombination

/-! The unique optimizer and its identification with the previously
formalized hypergraph construction, including the special case t = 3. -/
namespace Screening.Split
open Finset Screening.Hits Screening.Pairs Screening.Plane

def value (t s b : ℕ) := t + b + (s+2-b)*(t*b+t.choose 2)
def best (t s : ℕ) := max 1 ((2*s+7-t)/4)
def target (t s : ℕ) := value t s (best t s)

variable {s t b a : ℕ}

theorem twicePairs (t : ℕ) : 2*t.choose 2 + t = t*t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem best_range (ht : 3 ≤ t) (hs : 1 ≤ s) :
    1 ≤ best t s ∧ best t s ≤ s := by
  unfold best
  omega

theorem value_poly (hb : b ≤ s+1) (t : ℕ) :
    2*(value t s b : ℤ) = 2*t + 2*b +
      ((s:ℤ)+2-b)*(2*t*b + (t:ℤ)*t-t) := by
  have hp : 2*(t.choose 2 : ℤ) + t = (t:ℤ)*t := by exact_mod_cast twicePairs t
  unfold value
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show b ≤ s+2 by omega)]
  push_cast
  linear_combination ((s:ℤ)+2-b)*hp

theorem value_diff (ha : a ≤ s+1) (hb : b ≤ s+1) (t : ℕ) :
    2*(value t s a : ℤ) - 2*value t s b =
      ((a:ℤ)-b)*(2+t*(2*(s:ℤ)+5-t-2*a-2*b)) := by
  rw [value_poly ha, value_poly hb]
  ring

theorem unique_best (ht : 3 ≤ t) (hs : 1 ≤ s) (lo : 1 ≤ b)
    (hi : b ≤ s+1) (ne : b ≠ best t s) :
    value t s b < target t s := by
  have up := (best_range ht hs).2
  have h := value_diff (a:=best t s) (by omega : best t s ≤ s+1) hi t
  unfold target
  have pos : 0 < ((best t s:ℤ)-b)*(2+t*(2*(s:ℤ)+5-t-2*best t s-2*b)) := by
    by_cases q : b < best t s
    · apply mul_pos (by omega)
      have p : 0 ≤ 2*(s:ℤ)+5-t-2*best t s-2*b := by
        unfold best at *
        omega
      exact add_pos_of_pos_of_nonneg (by decide) (mul_nonneg (by omega) p)
    · apply mul_pos_of_neg_of_neg (by omega)
      have p : 2*(s:ℤ)+5-t-2*best t s-2*b ≤ -1 := by
        unfold best at *
        omega
      have w := mul_le_mul_of_nonneg_left p (show (0:ℤ) ≤ t by omega)
      omega
  omega

theorem value_le (ht : 3 ≤ t) (hs : 1 ≤ s) (lo : 1 ≤ b) (hi : b ≤ s+1) :
    value t s b ≤ target t s := by
  by_cases eq : b=best t s
  · exact eq ▸ le_rfl
  · exact (unique_best ht hs lo hi eq).le

theorem group_cost (ht : 3 ≤ t) (lo : 1 ≤ b) (hi : b ≤ s+1) :
    groupValue (t+s) t (s+2-b) = value t s b := by
  have d : t+s-(s+2-b) + 2 = t+b := by omega
  have h : capacity t (t+s-(s+2-b)) = t*b+t.choose 2 := by
    have p := capacity_formula (t:=t) (b:=t+s-(s+2-b)) (by omega) (by omega)
    nlinarith [twicePairs t, congrArg (fun j : ℕ => t*j) d]
  unfold groupValue value
  rw [h, show t+s+2-(s+2-b) = t+b by omega]

theorem profile_eq (ht : 3 ≤ t) (hs : 1 ≤ s) :
    profile (t+s) t = target t s := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j jm
    have p := mem_range.mp jm
    have e := group_cost (s:=s) (b:=s+1-j) ht (by omega) (by omega)
    rw [show s+2-(s+1-j) = j+1 by omega] at e
    exact e.le.trans (value_le ht hs (by omega) (by omega))
  · obtain ⟨l,u⟩ := best_range ht hs
    unfold target
    rw [← group_cost ht l (show best t s ≤ s+1 by omega)]
    exact below_profile (by omega) (by omega)

theorem attained (ht : 3 ≤ t) (hs : 1 ≤ s) :
    ∃ (H : Fam (Fin (target t s))) (T : Finset (Fin (target t s))),
      Ranked H 3 ∧ Minimum H T ∧ T.card=t ∧ (unionMin H (t+s)).card=target t s := by
  rw [← profile_eq ht hs]
  exact profile_lower (by omega) (by omega)

theorem boundary (h : 2*s ≤ t) :
    target t s = t+1+(s+1)*(t+1).choose 2 := by
  have p : best t s = 1 := by unfold best; omega
  unfold target value
  rw [p,Nat.choose_succ_succ,Nat.choose_one_right]
  simp

theorem cover_gain (ht : 3 ≤ t) (hs : t+1 ≤ 2*s) :
    target t (s+1) + 1 < target (t+1) s := by
  let k := best t (s+1)
  have hk : 2 ≤ k ∧ k ≤ s+1 := by unfold k best; omega
  have q := value_le (t:=t+1) (s:=s) (b:=k-1) (by omega) (by omega) (by omega) (by omega)
  refine lt_of_lt_of_le ?_ q
  change value t (s+1) k + 1 < value (t+1) s (k-1)
  unfold value
  rw [Nat.choose_succ_succ,Nat.choose_one_right,
      show s+2-(k-1) = s+1+2-k by omega]
  have a : (t+1)*(k-1)+(t+t.choose 2) = t*k+t.choose 2+(k-1) := by
    nlinarith [congrArg (fun n : ℕ => t*n) (show k-1+1=k by omega)]
  rw [a, Nat.mul_add (s+1+2-k) (t*k+t.choose 2)]
  have m := Nat.mul_le_mul (show 2 ≤ s+1+2-k by omega) (show 1 ≤ k-1 by omega)
  omega

theorem three (s : ℕ) :
    target 3 s = 5*s+10+(3*s*s+3)/4 := by
  have opt : best 3 s = s/2+1 := by unfold best; omega
  unfold target value
  rw [opt,show Nat.choose 3 2=3 by decide]
  have a : s = 2*(s/2) ∨ s = 2*(s/2)+1 := by omega
  rcases a with h|h
  · have u : (s+2-(s/2+1)) = s/2+1 := by omega
    rw [u]
    have sq := congrArg (fun n : ℕ => n*n) h
    apply Nat.le_antisymm
    · have : 4*((3+(s/2+1)+(s/2+1)*(3*(s/2+1)+3))) ≤
          4*(5*s+10)+3*s*s+3 := by nlinarith
      omega
    · have : 4*((3+(s/2+1)+(s/2+1)*(3*(s/2+1)+3))) ≥
          4*(5*s+10)+3*s*s := by nlinarith
      omega
  · have u : (s+2-(s/2+1)) = s/2+2 := by omega
    rw [u]
    have sq := congrArg (fun n : ℕ => n*n) h
    have : 4*((3+(s/2+1)+(s/2+2)*(3*(s/2+1)+3))) =
          4*(5*s+10)+3*s*s+1 := by nlinarith
    omega

end Screening.Split
