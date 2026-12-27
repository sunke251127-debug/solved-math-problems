import Patterns.ThreeBitSlope

/-!
# The best integer slack and every tie

After positive denominators have been cleared, the difference
from the best slope factors as (d-2)(d-3) at j=3. At j≥5 it
factors as (d-1)((j-2)d-6). The two small odd indices require a
separate comparison of the constant terms.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit

variable {j d : ℕ}

def best (j : ℕ) := if j=3 then 3 else if j=5 then 2 else 1

def tied (j d : ℕ) := (j=3 ∧ d=2) ∨ (j=5 ∧ d=1)

def top (j : ℕ) := slope j (best j)

theorem small_max (d : ℕ) (h : d ≠ 2) (hh : d ≠ 3) : slope 3 d < slope 3 3 := by
  have he : (0:ℝ) < ((d:ℝ)-2)*(d-3) := by
    rcases (by omega : d ≤ 1 ∨ 4 ≤ d) with he|he
    · have ht : (d:ℝ) ≤ 1 := by exact_mod_cast he
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have ht : 4 ≤ (d:ℝ) := by exact_mod_cast he
    exact mul_pos (by linarith) (by linarith)
  unfold slope
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith only [he]

theorem large_max (hj : 5 ≤ j) (hd : 2 ≤ d) (h : 7 ≤ j ∨ 3 ≤ d) :
    slope j d < slope j 1 := by
  have hu : 5 ≤ (j:ℝ) := by exact_mod_cast hj
  have hv : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have ht : 0 < ((j:ℝ)-2)*d-6 := by
    rcases h with h|h
    · have hi : 7 ≤ (j:ℝ) := by exact_mod_cast h
      nlinarith only [hi,hv]
    have hi : 3 ≤ (d:ℝ) := by exact_mod_cast h
    nlinarith only [hi,hu]
  have he := mul_pos (show 0 < (d:ℝ)-1 by linarith) ht
  unfold slope
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos he (show 0 < (j:ℝ)+2 by positivity)]

theorem zero_lt (j : ℕ) : slope j 0 < slope j 1 := by
  unfold slope
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity),← sub_pos]
  ring_nf
  positivity

theorem optimum (hj : 3 ≤ j) (ho : j%2=1) (d : ℕ) :
    slope j d < top j ∨ d = best j ∨ tied j d := by
  rcases (by omega : j=3 ∨ j=5 ∨ 7 ≤ j) with rfl|rfl|h
  · by_cases h : d = 2
    · exact .inr (.inr (.inl ⟨rfl,h⟩))
    by_cases hi : d = 3
    · exact .inr (.inl hi)
    exact .inl (small_max d h hi)
  · rcases (by omega : d=0 ∨ d=1 ∨ d=2 ∨ 3 ≤ d) with rfl|rfl|rfl|hd
    · exact .inl (by norm_num [top,best,slope])
    · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    · exact .inr (.inl rfl)
    exact .inl ((large_max (by decide : 5 ≤ 5) (by omega : 2 ≤ d) (.inr hd)).trans_eq
      (by norm_num [top,best,slope]))
  have he : best j=1 := by unfold best; split_ifs <;> omega
  rw [top,he]
  rcases (by omega : d=0 ∨ d=1 ∨ 2 ≤ d) with rfl|rfl|hd
  · exact .inl (zero_lt _)
  · exact .inr (.inl rfl)
  exact .inl (large_max (by omega) hd (.inl h))

theorem tied_eq (h : tied j d) : slope j d = top j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [top,best,slope]

theorem ceiling (hj : 3 ≤ j) (ho : j%2=1) (d : ℕ) : slope j d ≤ top j := by
  rcases optimum hj ho d with h|rfl|h
  · exact h.le
  · exact le_rfl
  exact (tied_eq h).le

end Patterns.Weighted.ThreeBit
