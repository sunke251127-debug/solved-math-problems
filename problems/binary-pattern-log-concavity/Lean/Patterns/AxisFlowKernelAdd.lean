import Patterns.AxisFlowKernelSingle

/-!
# Shifting at adjacent half-widths

When both half-widths fall between integers,
ordinary convexity pays for the rounding.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p n i j a b c s d u v h l t : ℕ}

theorem base_add (m : Model Z) (p n a h : ℕ) (hs : 1 ≤ s) :
    2*twin m p n a s (h+p) ≤
    twin m p n (a+h/2) s p + twin m p n (a+(h+1)/2) s p := by
  unfold twin
  rcases Nat.mod_two_eq_zero_or_one h with he|he
  · rw [show a+(h+1)/2=a+h/2 by omega,show a+(h+p)/2=a+h/2+p/2 by omega,
      show a+(h+p+1)/2=a+h/2+(p+1)/2 by omega]
    exact le_of_eq (by ring)
  rcases Nat.mod_two_eq_zero_or_one p with ht|ht
  · rw [show (p+1)/2=p/2 by omega,show a+(h+p)/2=a+h/2+p/2 by omega,
      show a+(h+p+1)/2=a+(h+1)/2+p/2 by omega]
    exact le_of_eq (by ring)
  have hh := base_mid (a:=a+h/2+p/2) (b:=a+(h+1)/2+(p+1)/2)
    (c:=a+(h+p)/2) m p n hs (by omega)
  rw [show a+(h+p+1)/2=a+(h+p)/2 by omega, show a+h/2+(p+1)/2=a+(h+p)/2 by omega,
    show a+(h+1)/2+p/2=a+(h+p)/2 by omega]
  linarith only [hh]

theorem base_shift (m : Model Z) (hp : 4 ≤ p) (hs : 3 ≤ s)
    (a h : ℕ) (hc : Compensated p n s) :
    (p:ℝ)*twin m p n a s (h+p) ≤
    ∑ t ∈ range p, twin m p n (a+t+1) s h := by
  have hl := base_single m hp hs (a+h/2) hc
  have hu := base_single m hp hs (a+(h+1)/2) hc
  have he := mul_le_mul_of_nonneg_left (base_add m p n a h (by omega : 1 ≤ s)) (Nat.cast_nonneg (α:=ℝ) p)
  have hf : (∑ t ∈ range p, twin m p n (a+t+1) s h) =
      ((∑ t ∈ range p, tier m p n 0 (a+h/2+t+1) s) +
       (∑ t ∈ range p, tier m p n 0 (a+(h+1)/2+t+1) s))/2 := by
    rw [← sum_add_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro t _
    rw [twin,show a+t+1+h/2=a+h/2+t+1 by omega,
      show a+t+1+(h+1)/2=a+(h+1)/2+t+1 by omega,div_eq_mul_inv]
  rw [hf]
  linarith only [hl,hu,he]

end Patterns.Weighted.AxisFlow
