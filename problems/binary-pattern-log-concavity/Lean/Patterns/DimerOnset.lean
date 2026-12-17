import Patterns.DimerLiteral
import Patterns.LongLayers

/-! The first change in the first three columns for transition 10
and an upward extra pattern. This computation includes the two preceding lengths. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset LongRow

private theorem one_shift (z : ℝ) (n p k r : ℕ) :
    table z n p 1 0 k r =
      (n.choose (k+r):ℝ)-(r:ℝ)*shifted n (k+r) p+
      ((r-1:ℕ):ℝ)*z*shifted n (k+r-2) p := by
  have hx (a : ℕ) : shifted n a 0=(n.choose a:ℝ) := by simp [shifted]
  simp [table,layer,term,sum_range_succ,hx]
  ring

private theorem up_row (w : Family) (hb : w.base=true) (hu : w.start=false)
    {n p : ℕ} (hp : w.a+w.b=p) (hq : 3 ≤ p) (hn : n ≤ p+1) (k : ℕ) :
    w.words (n+1) k=table w.z n p 1 0 k (k+1)+table w.z n p 1 0 k k := by
  rw [words_table w _ _ 1 (by omega) (by omega)]
  simp [model,offset,hb,hu,hp]

theorem onset (w : Family) (hb : w.base=true) (hu : w.start=false)
    {n p : ℕ} (hp : w.a+w.b=p) (hq : 3 ≤ p) (hn : n ≤ p+1) :
    w.words (n+1) 0=(n+1:ℕ).choose 1-(if n=p+1 then 1 else 0 : ℝ) ∧
    w.words (n+1) 1=((n+1).choose 3:ℝ)+(if n=p+1 then w.z else 0) ∧
    w.words (n+1) 2=((n+1).choose 5:ℝ) := by
  have hi (s : ℕ) (hs : 2 ≤ s) : shifted n s p=0 := by
    simp [shifted,Nat.choose_eq_zero_of_lt (by omega : n-p < s)]
  have h1 : shifted n 1 p=if n=p+1 then 1 else 0 := by
    by_cases h : n=p+1
    · simp [shifted,h]
    simp [shifted,h,show n-p=0 by omega]
  simp only [up_row w hb hu hp hq hn,one_shift,Nat.choose_succ_succ,Nat.cast_add]
  norm_num [hi _ (by decide : 2 ≤ 2),hi _ (by decide : 2 ≤ 3),hi _ (by decide : 2 ≤ 4),
    hi _ (by decide : 2 ≤ 5),h1]
  split <;> constructor <;> try constructor
  all_goals ring

private theorem next_choose (n k : ℕ) :
    (n.choose (k+1):ℝ)=(n.choose k:ℝ)*((n:ℝ)-k)/((k:ℝ)+1) := by
  by_cases h : k ≤ n
  · rw [eq_div_iff (by positivity)]
    have hh := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n k)
    rwa [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at hh
  simp [Nat.choose_eq_zero_of_lt (by omega : n < k+1), Nat.choose_eq_zero_of_lt (by omega : n < k)]

private theorem entry_form (w : Family) (hb : w.base=true) (hu : w.start=false)
    {n p : ℕ} (hp : w.a+w.b=p) (hq : 3 ≤ p) (hn : n ≤ p+2) (hm : 3 ≤ n) :
    w.rescaled 1 n 0=(n:ℝ)-(if n=p+2 then 1 else 0 : ℝ) ∧
    w.rescaled 1 n 1=((n:ℝ)*(n-1)*(n-2)/6+(if n=p+2 then w.z else 0))/(2*n-1) ∧
    w.rescaled 1 n 2=(n:ℝ)*(n-2)*(n-3)*(n-4)/(120*(2*n-1)) := by
  have hh : n-1+1=n := by omega
  have ht := onset w hb hu hp hq (by omega : n-1 ≤ p+1)
  simp only [hh,show (n-1=p+1) ↔ (n=p+2) by omega] at ht
  have hs : (w.capacity n:ℝ)=2*n-1 := by
    rw [capacity_cast]
    simp [span,offset,model,hb,hu,hh]
  have he : (3:ℝ) ≤ n := by exact_mod_cast hm
  have h1 : (n:ℝ)-1 ≠ 0 := by linarith
  have h2 : 2*(n:ℝ)-1 ≠ 0 := by linarith
  simp only [rescaled,Real.rpow_one,ht.1,ht.2.1,ht.2.2,Nat.choose_one_right,
    Nat.choose_zero_right,Nat.cast_one,div_one,Nat.cast_choose_two,hs,
    next_choose n 4,next_choose n 3,next_choose n 2]
  push_cast
  refine ⟨trivial,by ring,?_⟩
  rw [show 2*(n:ℝ)-1-1=2*(n-1) by ring]
  field_simp
  ring

def third (w : Family) (p : ℕ) : ℝ :=
  let B := w.rescaled 1
  B p 0*(B (p+1) 1*B (p+2) 2-B (p+1) 2*B (p+2) 1) -
    B p 1*(B (p+1) 0*B (p+2) 2-B (p+1) 2*B (p+2) 0) +
    B p 2*(B (p+1) 0*B (p+2) 1-B (p+1) 1*B (p+2) 0)

def onsetFactor (p z : ℝ) :=
  (p+1)*(p+2)*(2*p^2-11*p-9) + (24*p^2-42*p-90)*z

set_option maxHeartbeats 1100000 in
theorem third_eq (w : Family) (hb : w.base=true) (hu : w.start=false)
    {p : ℕ} (hp : w.a+w.b=p) (hq : 3 ≤ p) :
    w.third p= -(p:ℝ)*(p-2)*(p+1)*onsetFactor p w.z /
      (720*(2*p-1)*(2*p+1)*(2*p+3)) := by
  have h0 := entry_form w hb hu hp (by omega) (by omega) hq
  have h1 := entry_form w hb hu hp (by omega) (by omega : p+1 ≤ p+2) (by omega)
  have h2 := entry_form w hb hu hp (by omega) le_rfl (by omega)
  have he : (3:ℝ) ≤ p := by exact_mod_cast hq
  have h : 2*(p:ℝ)-1 ≠ 0 := by linarith
  simp only [third,h0.1,h0.2.1,h0.2.2,h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2,
    if_neg (by omega : p ≠ p+2),if_neg (by omega : p+1 ≠ p+2),onsetFactor]
  push_cast
  rw [show 2*((p:ℝ)+1)-1=2*p+1 by ring,show 2*((p:ℝ)+2)-1=2*p+3 by ring]
  generalize eq : 2*(p:ℝ)-1=q at h ⊢
  field_simp [h]
  rw [← eq]
  ring

end Patterns.Weighted.Family
