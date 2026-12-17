import Patterns.LengthOrder

/-! Closure under convolution and a mixed two-by-two minor. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {f g m : Coeffs}

def delay (f : Coeffs) (d i : ℕ) := f (i-d)

theorem Kernel.to_delay (hf : Kernel f) (d : ℕ) : Precedes f (delay f d) := by
  intro i j hij
  simpa only [delay,Nat.sub_zero,mul_comm (f j)] using
    hf.translate (Nat.zero_le d) hij

theorem delay_product (f g : Coeffs) (d : ℕ) (hf : f 0=0) :
    delay f d ⊛ g = delay (f ⊛ g) d := by
  rw [comm,comm f g]
  funext n
  simp only [delay,convolve,Nat.sub_sub,add_comm d]
  symm
  apply sum_subset (range_mono (by omega : n-d+1 ≤ n+1))
  intro i _ hi
  have := not_lt.mp (mt mem_range.mpr hi)
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ i+d), hf,mul_zero]

theorem Kernel.product (hf : Kernel f) (hg : Kernel g) : Kernel (f ⊛ g) := by
  refine ⟨by simp [convolve,hf.zero],convolve_nn hf.nn hg.nn,?_⟩
  intro i j d hij
  have h := (hf.to_delay d).product hg
  rw [delay_product _ _ d hf.zero] at h
  simpa only [delay,Nat.add_sub_cancel,mul_comm ((f ⊛ g) (j+d))] using
    h (i+d) (j+d) (by omega)

theorem Kernel.start (hf : Kernel f) {i : ℕ} (hi : 0 < f i) : 1 ≤ i := by
  by_contra! h
  rw [show i=0 by omega,hf.zero] at hi
  exact lt_irrefl _ hi

theorem Precedes.cross (h : Precedes g m) (hg : Kernel g) (hm : Kernel m)
    (i j d : ℕ) (hij : i ≤ j) :
    m i * g (j+d) ≤ m (i+d) * g j := by
  by_cases ht : 0 < m i * g (j+d)
  · have hp := h i (j+d) (by omega)
    rw [mul_comm (g (j+d))] at hp
    have hu := pos_of_mul_pos_right (ht.trans_le hp) (hg.nn _)
    apply le_of_mul_le_mul_right _ hu
    linarith only [mul_le_mul_of_nonneg_right (hm.cross i j d hij) (hg.nn (j+d)),
      mul_le_mul_of_nonneg_left (h j (j+d) (by omega)) (hm.nn (i+d))]
  · exact (le_of_not_gt ht).trans (mul_nonneg (hm.nn _) (hg.nn _))

end Patterns.Length
