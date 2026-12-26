import Patterns.ScoreThreeTiny
import Patterns.ScoreThreeReference

/-!
# Short patterns at the original cutoffs

At p = 1, directions III and IV can use the first odd column if
K = 1. At p = 2 in direction IV it is also important to distinguish
P = 1 from P = 2. Only the matching cutoffs require a quartic.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis FiniteAxis

variable {P K : ℕ} {z : ℝ} {c : Center}

def least (base start : Bool) (p : ℕ) :=
  if p = 1 then (if base || start then 7 else 6) else (if base then 9 else 8)

theorem length_le (hz : 0 ≤ z) (hi : 0 < c.row z 4) : least c.base c.start c.p ≤ c.n := by
  by_cases hp : c.p = 1
  · let u := c.atWeight 1 zero_le_one
    have h := (u.weighted_three_support hp c.n 4 c.hn (by decide)).mp
      ((c.row_transfer 4 hz one_pos).2 hi)
    cases hb : c.base <;> cases hu : c.start <;>
      norm_num [u,Center.atWeight,Family.index,Family.offset,Family.model,hb,hu,least,hp]
        at h ⊢ <;> omega
  have := c.hp
  change 1 ≤ c.p at this
  have ht := (c.support_fixed hz (by omega) 4).mp hi
  cases hb : c.base <;> norm_num [hb,least,hp] at ht ⊢ <;> omega

theorem odd_eq (hk : 1 ≤ K) (hr : K ≤ 3) (he : K ≠ 1) :
    firstOddAtLeast K = 3 := by
  rcases show K = 2 ∨ K = 3 by omega with rfl|rfl <;> decide

variable {Z : ℝ} (w : Family Z)

theorem edge_III_one (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : P ≤ 1) (hr : K ≤ 3)
    (hc : 0 ≤ firstCoeff P (firstOddAtLeast K) w.z) (he : w.a+w.b = 1)
    (hb : w.base = false) (hu : w.start = false) (n : ℕ) (hn : 6 ≤ n)
    (hi : 0 < w.words n 3) : reference P K w.z < w.gap false n 3 := by
  by_cases hf : K = 1
  · subst K
    apply first_gap w hp hl n hi
    rw [first_III w 1 n (by omega) hb hu]
    dsimp only
    rw [he]
    convert plain_III (x:=(n-6:ℕ)) (by positivity) w.hz using 2 <;> norm_cast <;> omega
  rw [odd_eq hk hr hf] at hc
  apply third_gap w hp hk (p:=P) le_rfl hr n hi
  rw [formula_III w P n (by omega) hb hu]
  dsimp only
  rw [he]
  have hP : P = 1 := by omega
  subst P
  convert III_one (x:=(n-6:ℕ)) (by positivity) w.hz ((small_iff w.hz).mp hc)
    using 2 <;> norm_cast <;> omega

theorem edge_IV_one (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : P ≤ 1) (hr : K ≤ 3)
    (hc : 0 ≤ firstCoeff P (firstOddAtLeast K) w.z) (he : w.a+w.b = 1)
    (hb : w.base = true) (hu : w.start = true) (n : ℕ) (hn : 7 ≤ n)
    (hi : 0 < w.words n 3) : reference P K w.z < w.gap false n 3 := by
  by_cases hf : K = 1
  · subst K
    apply first_gap w hp hl n hi
    rw [first_IV w 1 n (by omega) hb hu]
    dsimp only
    rw [he]
    convert plain_IV (x:=(n-7:ℕ)) (by positivity) w.hz using 2 <;> norm_cast <;> omega
  rw [odd_eq hk hr hf] at hc
  apply third_gap w hp hk (p:=P) le_rfl hr n hi
  rw [formula_IV w P n (by omega) hb hu]
  dsimp only
  rw [he]
  have hP : P = 1 := by omega
  subst P
  convert IV_one (x:=(n-7:ℕ)) (by positivity) w.hz ((small_iff w.hz).mp hc)
    using 2 <;> norm_cast <;> omega

theorem edge_IV_two (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : P ≤ 2) (hr : K ≤ 3)
    (hc : P = 2 → 0 ≤ firstCoeff P (firstOddAtLeast K) w.z) (he : w.a+w.b = 2)
    (hb : w.base = true) (hu : w.start = true) (n : ℕ) (hn : 9 ≤ n)
    (hi : 0 < w.words n 3) : reference P K w.z < w.gap false n 3 := by
  by_cases hf : K = 1
  · subst K
    apply first_gap w hp hl n hi
    rw [first_IV w 2 n (by omega) hb hu]
    dsimp only
    rw [he]
    convert plain_IV_two (x:=(n-9:ℕ)) (by positivity) w.hz using 2 <;> norm_cast <;> omega
  rw [odd_eq hk hr hf] at hc
  apply third_gap w hp hk (p:=P) le_rfl hr n hi
  rw [formula_IV w P n (by omega) hb hu]
  dsimp only
  rw [he]
  rcases show P=1 ∨ P=2 by omega with rfl|rfl
  · convert IV_two_lower (x:=(n-9:ℕ)) (by positivity) w.hz using 2 <;> norm_cast <;> omega
  convert IV_two (x:=(n-9:ℕ)) (by positivity) w.hz ((double_iff w.hz).mp (hc rfl))
    using 2 <;> norm_cast <;> omega

end Patterns.Weighted.ScoreThree
