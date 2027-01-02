import Patterns.ManyRootsWalk
import Patterns.SpaceLimit

/-!
# Integer certificates for short coefficient lists

The arithmetic uses natural descending factorials and integer
subtraction. A proof that all higher coefficients vanish makes
a short list an identity in the weight, including weight zero.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Axis Joint Space Finset

variable {c : Center} {k m : ℕ} {z : ℝ}

def entry (p b s n r i : ℕ) : ℤ :=
  piece p s n r i b + b * piece p s n (r-1) i b

theorem entry_eq {p b s n r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (h : n < s+r+2*p) (i : ℕ) :
    (entry p b s n r i : ℝ) = term p b s n r i b := by
  obtain _|r := r
  · omega
  rw [entry,term,Nat.add_sub_cancel]
  push_cast
  rw [piece_eq hp (by omega : n < b+s+(r+1)+2*p)]
  by_cases hb : b=0
  · rw [hb,Nat.cast_zero,zero_mul,zero_mul]
  rw [piece_eq hp (by omega : n < b+s+r+2*p)]

theorem compute (hp : 2 ≤ c.p) (hk : 1 ≤ k)
    (h : c.n < k+degreeShift c+(k+rowShift c)+2*c.p) (i : ℕ) :
    coeff c k i =
      (entry c.p (boundary c) (k+degreeShift c) c.n (k+rowShift c) i : ℝ) :=
  (entry_eq (b:=boundary c) (s:=k+degreeShift c) (r:=k+rowShift c) hp (by omega) h i).symm

theorem top_bound (hp : 2 ≤ c.p)
    (h : c.n < k+degreeShift c+(k+rowShift c)+(c.p-2)*(m+1)) :
    atMost c k m := by
  apply degree_le c hp
  intro i hi _
  have := Nat.mul_le_mul_left (c.p-2) (show m+1 ≤ i from hi)
  omega

theorem row_sum (hz : 0 ≤ z) (h : atMost c k m) :
    c.row z k = ∑ i ∈ range (m+1), z^i * coeff c k i := by
  let M := max m ((k+rowShift c)/2)
  rw [← literal c hz k M (le_max_right _ _)]
  exact (truncate (p:=c.p) (b:=boundary c) (s:=k+degreeShift c)
    (n:=c.n) (r:=k+rowShift c) (a:=offset c) h (show m ≤ M from le_max_left _ _) z).symm

theorem constant (hz : 0 ≤ z) (h : atMost c k 0) :
    c.row z k = coeff c k 0 := by
  rw [row_sum hz h]
  simp

theorem affine (hz : 0 ≤ z) (h : atMost c k 1) :
    c.row z k = coeff c k 0 + coeff c k 1 * z := by
  rw [row_sum hz h,sum_range_succ _ 1]
  simp [mul_comm]

theorem quadratic (hz : 0 ≤ z) (h : atMost c k 2) :
    c.row z k = coeff c k 0 + coeff c k 1 * z + coeff c k 2 * z^2 := by
  rw [row_sum hz h,sum_range_succ _ 2,sum_range_succ _ 1]
  simp [mul_comm]

end Patterns.Weighted.ManyRoots
