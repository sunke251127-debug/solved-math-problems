import Ascent.CompactBinary
import Ascent.CompactTransfer
import Ascent.Inflation

open Matrix PowerSeries
open scoped Matrix

namespace Ascent.MatrixGF

open CompactTransfer
noncomputable section

/-- Sum the entries of the inverse-matrix solution at all possible first
    record states (i,r-i), with i ranging from zero to r-1. -/
def matrixTail (r : Nat) : PowerSeries ℚ :=
  ∑ i ∈ Finset.range r, if hi : i < r then
    ((1-kernel r)⁻¹ *ᵥ stopSeries) (ofBE i (r-i) (by omega) (by omega)) else 0

theorem matrixTail_coeff (r L : Nat) : coeff (L+1) (matrixTail r) =
    (∑ i ∈ Finset.range r, CompactRecords.count L i (r-i) : ℕ) := by
  rw [matrixTail,← actual_solution r,map_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi),state_coeff_succ]; rfl

/-- A coefficientwise locally finite sum. A binary prefix of length h+1
    contributes the indicated tail at remaining length n-h. For each r>0
    the two prefix lengths are 2r and 2r+1. The constant one in every
    coefficient collects the empty word and all purely binary words. -/
def withPrefixes (tail : Nat → PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun
  | 0 => 1
  | n+1 => 1 + ∑ h ∈ Finset.range n, coeff (n-h) (tail ((h+1)/2))

theorem prefix_lengths {h r : Nat} (_hr : 0 < r) :
    (h+1)/2 = r ↔ h+1 = 2*r ∨ h+1 = 2*r+1 := by omega

theorem compressed_eq_matrix : Inflation.compressed = withPrefixes matrixTail := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have hc : Compression.compressedCount 0 = 1 := by decide
    simp [Inflation.compressed,withPrefixes,hc]
  | succ n =>
    simp only [Inflation.compressed,withPrefixes,coeff_mk,CompactRecords.compressed_by_records,
      Nat.cast_add,Nat.cast_one,Nat.cast_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro h hh
    have hlt := Finset.mem_range.mp hh
    conv_rhs => rw [show n-h = (n-h-1)+1 by omega,matrixTail_coeff,Nat.cast_sum]

/-- Formula (5) for the original uncompressed avoidance counts. -/
theorem ordinary_eq_matrix :
    Inflation.ordinary = (withPrefixes matrixTail).subst Inflation.runWeight := by
  rw [Inflation.ordinary_eq_subst,compressed_eq_matrix]

end
end Ascent.MatrixGF
