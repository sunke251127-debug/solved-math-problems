import Patterns.PathWeights

/-! An explicit linear factor for the distinguished first dimer. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)

/-- Multiply out the fraction of tilings that start with a dimer. -/
theorem tile_factor (r i : ℕ) (hi : 1 ≤ i) (hr : i ≤ r) :
    (i:ℝ)*w.z*w.tile r i =
      ((i:ℝ)*w.z+(w.c-w.z)*((r:ℝ)-i)) * (T r i:ℝ) * w.z^(r-i) := by
  by_cases h : r=i
  · subst r
    simp [T]
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2, by omega⟩
  have hj : j ≤ k := by omega
  have hit : (j+1)*T k j = (k+2-(j+1))*T (k+2) (j+1) := by
    simp only [T, if_pos hj, if_pos (show j+1 ≤ k+2 by omega),
      show k+2-(j+1)=k-j+1 by omega]
    simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq j (k-j)
  have hs : ((j:ℝ)+1)*T k j = ((k:ℝ)+2-((j:ℝ)+1))*T (k+2) (j+1) := by
    have hu : ((j+1:ℕ):ℝ)*T k j = ((k+2-(j+1):ℕ):ℝ)*T (k+2) (j+1) := by
      exact_mod_cast hit
    rw [Nat.cast_sub (show j+1 ≤ k+2 by omega)] at hu
    push_cast at hu
    exact hu
  have hv : (T (k+2) (j+1):ℝ) = T k j + (T (k+1) j:ℝ) := by
    exact_mod_cast Cassini.T_recur _ _
  simp only [tile, plain, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    show k+2-(j+1)=k-j+1 by omega, show k+1-j=k-j+1 by omega, pow_succ]
  linear_combination (w.c-w.z) * w.z * w.z^(k-j) * hs -
    ((j:ℝ)+1) * w.z^2 * w.z^(k-j) * hv

theorem zero_support (r i : ℕ) (hz : w.z=0) (h : i+1 < r) : w.tile r i = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2, by omega⟩
  cases i with
  | zero => exact w.tile_start _
  | succ i =>
    rw [tile,plain,plain,hz,zero_pow (by omega : k+1-i ≠ 0),zero_pow (by omega : k-i ≠ 0)]
    ring

end Law
end Patterns.EdgePath
