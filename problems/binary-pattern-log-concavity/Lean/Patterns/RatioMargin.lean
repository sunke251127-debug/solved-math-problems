import Patterns.RatioRows

/-!
# The same estimate in all four orientations

The ordinary score k and its degree s are at most the odd row
index r and r+1, respectively. The smaller of s+1 and p+2 is
therefore enough in the denominator of the kernel bound.
-/

noncomputable section
namespace Patterns.Weighted.Ratio

variable {p P m k j s : ℕ}

theorem weight (hj : j ≤ 2*m+1) (hp : j ≤ p) (hk : k ≤ 2*m+1) (hs : s ≤ k+1) :
    (k+1)*s*(j+2) ≤ 4*(m+1)^2 * min (s+1) (p+2) := by
  have he : s*(j+2) ≤ (2*m+2)*min (s+1) (p+2) := by
    rcases le_total (s+1) (p+2) with h|h
    · rw [min_eq_left h]
      calc
        _ ≤ s*(2*m+3) := Nat.mul_le_mul_left _ (by omega)
        _ = (2*m+2)*s+s := by ring
        _ ≤ (2*m+2)*s+(2*m+2) := Nat.add_le_add_left (by omega) _
        _ = _ := by ring
    rw [min_eq_right h]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ = (k+1)*(s*(j+2)) := by ring
    _ ≤ (2*m+2)*((2*m+2)*min (s+1) (p+2)) := Nat.mul_le_mul (by omega) he
    _ = _ := by ring

theorem margin (hP : 1 ≤ P) (hp : P ≤ p) (hj : j ≤ P)
    (hr : j ≤ 2*m+1) (hk : k ≤ 2*m+1) (hs : s ≤ k+1) (hl : 1 ≤ s) (d : ℕ) :
    ((k:ℝ)+1)*s/(4*((m:ℝ)+1)^2) * A p (s+1) (d+p+1) < 4/(((j:ℝ)+2)*(P:ℝ)^2) := by
  let w := min (s+1) (p+2)
  have h₁ : 2 ≤ w := by unfold w; omega
  have h₂ : 2 ≤ w*p := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul h₁ (hP.trans hp)
  have hh := bound (show p < d+p+1 by omega) (min_le_right _ _) h₂ (min_le_left _ _)
  refine (mul_lt_mul_of_pos_left hh (show 0 < ((k:ℝ)+1)*s/(4*((m:ℝ)+1)^2) by positivity)).trans_le ?_
  have he : ((k:ℝ)+1)*s*(j+2)*(P:ℝ)^2 ≤ 4*((m:ℝ)+1)^2*w*(p:ℝ)^2 := by
    exact_mod_cast Nat.mul_le_mul (weight hr (hj.trans hp) hk hs) (Nat.pow_le_pow_left hp 2)
  have hw : 0 < (w:ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hP
  have hp'' : 0 < (p:ℝ) := by exact_mod_cast hP.trans hp
  change _ * (4/((w:ℝ)*p^2)) ≤ _
  field_simp
  linarith only [he]

end Patterns.Weighted.Ratio
