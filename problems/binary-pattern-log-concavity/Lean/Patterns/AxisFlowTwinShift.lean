import Patterns.AxisFlowTwin

/-!
# Adding a single step to a midpoint

When both half steps land between integers the
sum has an integer midpoint. Ordinary convexity
gives exactly the required comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

theorem twin_add (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 0 (a+(h+p))) (hs : s ≤ R) :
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
  have hh := midpoint_sum m hp hr (Nat.zero_le _)
    (ha.earlier (by omega : a+h/2+p/2 ≤ a+(h+p)))
    (ha.earlier (by omega : a+(h+1)/2+(p+1)/2 ≤ a+(h+p)))
    (ha.earlier (by omega : a+(h+p)/2 ≤ a+(h+p))) hs (by omega)
  rw [show a+(h+p+1)/2=a+(h+p)/2 by omega, show a+h/2+(p+1)/2=a+(h+p)/2 by omega,
    show a+(h+1)/2+p/2=a+(h+p)/2 by omega]
  linarith only [hh]

theorem twin_sum (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 0 (a+(h+p))) (hs : s ≤ R) (hc : Compensated p n s) :
    (p:ℝ)*twin m p n a s (h+p) ≤
    ∑ t ∈ range p, twin m p n (a+t+1) s h := by
  have hl := twin_single m hp hr (ha.earlier (by omega : a+h/2+p ≤ a+(h+p))) hs hc
  have hu := twin_single m hp hr (ha.earlier (by omega : a+(h+1)/2+p ≤ a+(h+p))) hs hc
  have he := mul_le_mul_of_nonneg_left (twin_add m hp hr ha hs) (Nat.cast_nonneg (α:=ℝ) p)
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
