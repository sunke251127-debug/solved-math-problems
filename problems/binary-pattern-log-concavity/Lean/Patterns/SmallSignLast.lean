import Patterns.SmallSignLiteral

/-!
# The last product when one neighbor admits an extra dimer

The convolution at the sum of the two degree bounds has just
one potentially nonzero summand. Above that index it vanishes.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open Axis DimerSign Finset

variable {c : Center} {l m u : ℕ} {f g : ℤ → ℝ} {t : ℤ}

theorem after_product (hf : Supported f l) (hg : Supported g u)
    (h : (l:ℤ)+u < t) : convolve t f g = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : f i=0
  · rw [hi,zero_mul]
  have := (hf i hi).2
  have he : g (t-i)=0 := by
    by_contra hj
    have := (hg _ hj).2
    omega
  rw [he,mul_zero]

theorem last_product (hf : Supported f l) (hg : Supported g u) (h : t=(l:ℤ)+u) :
    convolve t f g = f l * g u := by
  unfold convolve
  rw [sum_eq_single_of_mem (l:ℤ) (mem_Icc.mpr (by omega))]
  · rw [show t-l=(u:ℤ) by omega]
  intro i _ hi
  by_cases he : f i=0
  · rw [he,zero_mul]
  have := (hf i he).2
  have hj : g (t-i)=0 := by
    by_contra hv
    have := (hg _ hv).2
    omega
  rw [hj,mul_zero]

theorem after_last (hl : Space.atMost c (c.k-1) (m+1))
    (hm : Space.atMost c c.k m) (hr : Space.atMost c (c.k+1) m)
    (ht : 2*(m:ℤ)+1 < t) : det c t = 0 := by
  rw [det,after_product (entries hm) (entries hm) (by omega : (m:ℤ)+m < t),
    after_product (entries hl) (entries hr) (by omega : ((m+1:ℕ):ℤ)+m < t),sub_zero]

theorem last_det (hl : Space.Top c (c.k-1) (m+1))
    (hm : Space.atMost c c.k m) (hr : Space.Top c (c.k+1) m) :
    det c (2*(m:ℤ)+1) = -(Space.coeff c (c.k-1) (m+1) * Space.coeff c (c.k+1) m) ∧
      det c (2*(m:ℤ)+1) < 0 := by
  rw [det,after_product (entries hm) (entries hm) (by omega : (m:ℤ)+m < 2*(m:ℤ)+1),
    last_product (entries hl.bound) (entries hr.bound)
      (show 2*(m:ℤ)+1=((m+1:ℕ):ℤ)+m by omega),entry_nat,entry_nat,zero_sub]
  exact ⟨rfl,neg_neg_of_pos (mul_pos hl.pos hr.pos)⟩

end Patterns.Weighted.SmallSign
