import Patterns.DimerSignTop

/-!
# The alternating layer in the six-bit comparison

In equation (8), the index i=j−a measures the distance from
the first possible loss. Before the midpoint the recovered
coefficient is at least (a+1) times that loss.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open DimerSign

variable {n m i j : ℤ}

theorem bin_step (hi : 0 ≤ i) (h : 2*i+1 ≤ n) :
    bin n i ≤ bin n (i+1) := by
  have hi' : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have h' : 2*(i:ℝ)+1 ≤ n := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)+1 by positivity)
  rw [horizontal]
  exact mul_le_mul_of_nonneg_left (by linarith) (bin_nonneg _ _)

theorem bin_chain (hi : 0 ≤ i) (d : ℕ) (h : 2*(i+d) ≤ n) :
    bin n i ≤ bin n (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact (ih (by omega)).trans (bin_step (by omega) (by omega))

theorem bin_inside (hi : 0 ≤ i) (h : i ≤ j) (hj : i+j ≤ n) :
    bin n i ≤ bin n j := by
  rcases le_total (2*j) n with hn|hn
  · have he := bin_chain hi (j-i).toNat (n:=n) (by omega)
    rwa [show i+((j-i).toNat:ℤ)=j by omega] at he
  have he := bin_chain hi (n-j-i).toNat (n:=n) (by omega)
  rw [bin_symm n j]
  rwa [show i+((n-j-i).toNat:ℤ)=n-j by omega] at he

theorem bin_difference (m i : ℤ) :
    (m:ℝ)*(bin (m-1) i - bin (m-1) (i-1)) =
      ((m:ℝ)-2*i)*bin m i := by
  have he := diagonal (m-1) (i-1)
  rw [sub_add_cancel,sub_add_cancel,Int.cast_sub,Int.cast_sub,
    Int.cast_one,sub_add_cancel,sub_add_cancel] at he
  linarith only [he,vertical m i]

theorem parity (hi : 0 ≤ i) (h : i < j) (hj : i+j ≤ m-1) :
    ((j:ℝ)-i+1)*bin m i ≤
      (m:ℝ)*(2*(bin (m-1) j - bin (m-1) i) +
        bin (m-1) (j-1) - bin (m-1) (i-1)) := by
  have h₁ := bin_inside hi h.le hj
  have h₂ := bin_inside hi (show i ≤ j-1 by omega) (n:=m-1) (by omega)
  have h₃ : (j:ℝ)-i+1 ≤ (m:ℝ)-2*i := by
    exact_mod_cast (show j-i+1 ≤ m-2*i by omega)
  have hm : 0 ≤ (m:ℝ) := by exact_mod_cast (show 0 ≤ m by omega)
  calc
    _ ≤ ((m:ℝ)-2*i)*bin m i := mul_le_mul_of_nonneg_right h₃ (bin_nonneg _ _)
    _ = (m:ℝ)*(bin (m-1) i - bin (m-1) (i-1)) := (bin_difference m i).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hm

end Patterns.Weighted.SmallSign
