import Patterns.WeightedRows

/-!
# The rational competitor of width six

After canceling the tiling coefficients, this function is the
normalized slope at n=2k+3 in orientation III. Its maximum
occurs at six before a cutoff is imposed.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate

variable {k j K : ℕ}

def top (x : ℝ) := 36*(x+1)*(x+2)*(x-2)*(2*x-3)

def bottom (x : ℝ) := (2*x+1)^2*(2*x+2)^2*(2*x+3)

def eight (k : ℕ) := top k / bottom k

theorem eight_diff (x : ℝ) :
    top (x+6)*bottom (x+6+1) - top (x+6+1)*bottom (x+6) =
      234057600+x*(2427099120+x*(2291614272+x*(954902304+x*(221645808+
        x*(30794688+x*(2557440+x*(117504+2304*x))))))) := by
  unfold top bottom
  ring

theorem bottom_pos (k : ℕ) : 0 < bottom k := by
  unfold bottom
  positivity

theorem eight_down (hk : 6 ≤ k) : eight (k+1) < eight k := by
  rw [eight,eight,div_lt_div_iff₀ (bottom_pos _) (bottom_pos _),← sub_pos,Nat.cast_succ]
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.cast_add,Nat.cast_ofNat,add_comm (6:ℝ) (x:ℝ),eight_diff]
  positivity

theorem eight_strict (hk : 6 ≤ k) (hj : k < j) : eight j < eight k := by
  change k+1 ≤ j at hj
  induction j,hj using Nat.le_induction with
  | base => exact eight_down hk
  | succ j hj ih => exact (eight_down (by omega : 6 ≤ j)).trans ih

theorem eight_base (hk : 3 ≤ k) (hl : k < 6) : eight k < eight 6 := by
  rcases (by omega : k=3 ∨ k=4 ∨ k=5) with rfl|rfl|rfl <;> norm_num [eight,top,bottom]

theorem eight_best (hk : 3 ≤ k) (hc : K ≤ k) (hn : k ≠ max 6 K) :
    eight k < eight (max 6 K) := by
  rcases lt_or_ge k 6 with h|h
  · rw [max_eq_left (show K ≤ 6 by omega)]
    exact eight_base hk h
  exact eight_strict (le_max_left _ _) (by omega)

theorem eight_max : eight 6 = 864/5915 := by norm_num [eight,top,bottom]

theorem eleven (hK : K ≤ 11) : 1/8 < eight (max 6 K) := by
  have he : 1/8 < eight 11 := by norm_num [eight,top,bottom]
  by_cases h : 11 = max 6 K
  · rwa [← h]
  exact he.trans (eight_best (by decide) hK h)

theorem twelve (hK : 12 ≤ K) : eight K ≤ eight 12 := by
  rcases eq_or_lt_of_le hK with h|h
  · rw [h]
  exact (eight_strict (by decide) h).le

end Patterns.Weighted.FixedRate
