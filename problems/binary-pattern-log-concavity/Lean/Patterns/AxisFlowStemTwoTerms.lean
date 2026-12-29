import Patterns.AxisFlowStemSupport

/-!
# Two terms in every unmarked odd row

At length five there are four placements of a single pair.
Keeping just these placements and the shortest terms gives a
bound uniform in the number of pairs and in the binomial degree.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial Finset

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem double_term (m : Model Z) (n s i a : ℕ) :
    m.z^i*shifted n s (a+i) ≤ row m 1 s n (2*i) a := by
  simpa using WideRow.doubles m 1 s n i a

theorem single_term (m : Model Z) (n s i a : ℕ) :
    m.z^i*((i:ℝ)+1)*shifted n s (a+i+1) ≤ row m 1 s n (2*i+1) a := by
  simpa [WideRow.spanSum] using WideRow.ordinary m 1 s n i a

theorem longer (he : m.boundary=0) (hi : 2 ≤ i) (n s a : ℕ) :
    m.z^i*(((i:ℝ)+1)*m.z*shifted n s (a+i+1)+4*shifted n s (a+i+2)) ≤
      m.z*row m 1 s n (2*i+1) a := by
  have hz := m.hz
  induction i,hi using Nat.le_induction generalizing a with
  | base =>
    have hh := Fibre.shift_nn n s (a+5)
    norm_num [row,he,Nat.add_assoc]
    linarith only [mul_nonneg hz hh]
  | succ j _ ih =>
    have h := mul_le_mul_of_nonneg_left (ih (a+1)) hz
    have hd := mul_le_mul_of_nonneg_left (double_term m n s (j+1) (a+1)) hz
    rw [show 2*(j+1)+1=2*j+1+2 by omega,row,
      show 2*j+1+1=2*(j+1) by omega,Nat.cast_succ]
    simp only [sum_range_succ,sum_range_zero,zero_add,add_zero] at *
    rw [show a+1+j=a+(j+1) by omega] at h
    rw [show a+1+(j+1)=a+(j+1)+1 by omega] at hd
    simp only [pow_succ] at hd ⊢
    linarith only [h,hd]

end Stem

end Patterns.Weighted.AxisFlow
