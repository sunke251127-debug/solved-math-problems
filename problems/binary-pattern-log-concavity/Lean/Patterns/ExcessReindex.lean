import Patterns.ExcessRows

/-!
# Replace the number of dimers by the number of single steps

At fixed excess, the new summation range no longer grows with
the score. Both excluded tails of the old sum vanish, one by
the tiling coefficient and one by the guarded shift.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Finset

variable {r s m n a i j : ℕ}

def singles (m : ℕ) := (range (m+1)).filter fun j => (m-j)%2=0

def dimers (r m : ℕ) := (range (r+1)).filter fun i => 2*i ≤ r ∧ r-2*i ≤ m

def weight (z : ℝ) (r s m j : ℕ) :=
  (((r+j)/2).choose j : ℝ) * z^((r-j)/2) * ((s+(m-j)/2).choose ((m-j)/2) : ℝ)

theorem singles_iff : j ∈ singles m ↔ j ≤ m ∧ (m-j)%2=0 := by
  rw [singles,mem_filter,mem_range,Nat.lt_succ_iff]

theorem from_dimers (hm : m ≤ r) (he : 2*n = 2*a+r+2*s+m) :
    (dimers r m).image (fun i => r-2*i) = singles m := by
  ext j
  rw [mem_image,singles_iff]
  simp only [dimers,mem_filter,mem_range]
  constructor
  · rintro ⟨i,⟨hi,hu,hj⟩,rfl⟩
    exact ⟨hj,by omega⟩
  rintro ⟨hj,hv⟩
  exact ⟨(r-j)/2,⟨by omega,by omega,by omega⟩,by omega⟩

theorem dimer_sum (z : ℝ) (he : 2*n = 2*a+r+2*s+m) :
    plain z s n r a = ∑ i ∈ dimers r m, term z s n r a i := by
  unfold plain dimers
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro i hi hx
  rcases lt_or_ge r (2*i) with hu|hu
  · exact term_out _ _ _ _ hu
  have ht : m < r-2*i := lt_of_not_ge fun h => hx (mem_filter.mpr ⟨hi,hu,h⟩)
  rw [term,shifted]
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-(a+(r-i)) < s),Nat.cast_zero,mul_zero]
  exact mul_zero _

theorem weight_eq (z : ℝ) (he : 2*n = 2*a+r+2*s+m) (hi : i ∈ dimers r m) :
    term z s n r a i = weight z r s m (r-2*i) := by
  obtain ⟨_,hu,hv⟩ := mem_filter.mp hi
  have hs : n-(a+(r-i)) = s+(m-(r-2*i))/2 := by omega
  rw [term,weight,shifted,if_pos (by omega),hs,show (r+(r-2*i))/2=r-i by omega,
    show (r-(r-2*i))/2=i by omega,Nat.choose_symm_add,
    Nat.choose_symm_of_eq_add (show r-i=i+(r-2*i) by omega)]

theorem reindex (z : ℝ) (hm : m ≤ r) (he : 2*n = 2*a+r+2*s+m) :
    plain z s n r a = ∑ j ∈ singles m, weight z r s m j := by
  rw [dimer_sum z he,← from_dimers hm he,sum_image]
  · exact sum_congr rfl fun i hi => weight_eq z he hi
  intro i hi k hk h
  change i ∈ dimers r m at hi
  change k ∈ dimers r m at hk
  obtain ⟨_,h₁,_⟩ := mem_filter.mp hi
  obtain ⟨_,h₂,_⟩ := mem_filter.mp hk
  dsimp only at h
  omega

end Patterns.Weighted.Excess
