import Patterns.AvoidKernels

/-! Place the weighted row at total length N+1. Convolution
with the unrestricted factor increments its binomial index, and
at z=0 convolution with the capped factor increments the row. -/

noncomputable section
namespace Patterns.Weighted.Avoid
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} (m : Model Z) (p : ℕ)

def free (r s : ℕ) : Coeffs
  | 0 => 0
  | n+1 => plain m p r n s

def track (r s : ℕ) : Coeffs
  | 0 => 0
  | n+1 => row m p s n r 0

theorem start : free m p 0 0 = unitPart := by
  funext i
  cases i <;> simp [free,plain,row,shifted,unitPart]

theorem unrestricted (hp : 1 ≤ p) (r s : ℕ) :
    unitPart ⊛ free m p r s = free m p r (s+1) := by
  funext i
  induction i with
  | zero => simp [convolve,free]
  | succ n ih =>
    rw [unit_step,ih]
    cases n with
    | zero => simp [free,plain_init m p r (s+1) hp]
    | succ n => rw [free,free,free,plain_pascal]

private theorem width (g : Coeffs) (h : g 0=0) (n : ℕ) :
    (capped p ⊛ g) (n+1) = ∑ i ∈ range p, g (n-i) := by
  unfold convolve
  rw [sum_range_succ']
  simp only [capped,Nat.succ_sub_succ_eq_sub,show ¬1 ≤ 0 by omega,false_and,
    if_false,zero_mul,add_zero,ite_mul,one_mul]
  have he (i : ℕ) : (1 ≤ i+1 ∧ i+1 ≤ p) ↔ i < p := by omega
  simp only [he,← sum_filter]
  have hh : (range (n+1)).filter (fun i => i < p) ⊆ range p :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  apply sum_subset hh
  intro i hi hh'
  have := mem_range.mp hi
  simp only [mem_filter,mem_range] at hh'
  rwa [Nat.sub_eq_zero_of_le (by omega : n ≤ i)]

private theorem free_shift (r s n i : ℕ) :
    free m p r s (n-i) = row (bare m) p s n r (i+1) := by
  rw [row_shift]
  split
  next h =>
    rw [show n-i=n-(i+1)+1 by omega,free]
    rfl
  next h => rw [Nat.sub_eq_zero_of_le (by omega : n ≤ i),free]

theorem restricted (hz : m.z=0) (r s : ℕ) :
    capped p ⊛ free m p r s = free m p (r+1) s := by
  funext i
  cases i with
  | zero => simp [convolve,free]
  | succ n =>
    rw [width _ _ (by rfl),free,plain]
    simp only [free_shift]
    cases r with
    | zero => simp [row,bare]
    | succ r =>
      rw [row]
      simp [show (bare m).z=0 from hz]

theorem advance_step (hp : 1 ≤ p) (hz : m.z=0) (r s : ℕ) :
    step p ⊛ free m p r s = free m p (r+1) (s+1) := by
  rw [step,Length.assoc,unrestricted m p hp,restricted m p hz]

theorem track_zero (s : ℕ) : track m p 0 s = free m p 0 s := by
  funext i
  cases i <;> simp [track,free,plain,row]

theorem track_succ (r s : ℕ) :
    track m p (r+1) s = free m p (r+1) s + m.boundary • free m p r s := by
  funext i
  cases i with
  | zero => simp [track,free]
  | succ i => simp [track,free,row_decomp]

end Patterns.Weighted.Avoid
