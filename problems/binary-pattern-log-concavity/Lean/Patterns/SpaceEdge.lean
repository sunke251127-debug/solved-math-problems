import Patterns.SpaceSupport

/-!
# A closed coefficient formula near the support boundary

With fewer than p units left over after the required shifts,
the ordinary walk is a single binomial. The second summand
records the boundary. It vanishes at a completely tiled row.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Finset

variable {p b s n r i S : ℕ}

def head (b s r i S : ℕ) : ℝ :=
  let T := s+(r-2*i)
  ((r-i).choose i : ℝ) * ((T+S-b).choose T : ℝ) +
    b * ((r-1-i).choose i : ℝ) * ((T+S-b).choose (T-1) : ℝ)

theorem core_near (hp : 2 ≤ p) (hr : 2*i ≤ r)
    (h : n < b+s+r+(p-2)*i+p) (hn : b+i*p ≤ n) :
    core p s n r i b =
      ((r-i).choose i : ℝ) * ((n-(b+i*p)).choose (s+(r-2*i)) : ℝ) := by
  have he := cost hp hr b s
  rw [core,near (by omega : n < b+i*p+s+(r-2*i)+p),shifted,if_pos hn]

theorem edge (hp : 2 ≤ p) (hb : b ≤ 1) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hi : 2*i ≤ r) (hS : S < p) (hn : n = s+r+(p-2)*i+S) :
    term p b s n r i b = head b s r i S := by
  obtain _|r := r
  · omega
  have he := cost hp hi b s
  have hl : b+i*p ≤ n := by omega
  have hu : n-(b+i*p) = s+(r+1-2*i)+S-b := by omega
  rw [term,core_near hp hi (by omega) hl,hu]
  unfold head
  dsimp only
  rw [Nat.add_sub_cancel]
  by_cases h : b = 0
  · simp only [h,Nat.cast_zero,zero_mul,add_zero]
  rcases le_or_gt (2*i) r with ht|ht
  · rw [core_near hp ht (by omega) hl,hu,
      show s+(r+1-2*i)-1 = s+(r-2*i) by omega,mul_assoc]
  rw [over ht,Nat.choose_eq_zero_of_lt (by omega : r-i < i),
    Nat.cast_zero,mul_zero,mul_zero]

end Patterns.Weighted.Space
