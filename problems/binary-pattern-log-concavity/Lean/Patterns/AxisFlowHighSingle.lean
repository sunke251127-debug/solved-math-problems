import Patterns.AxisFlowHighPrice

/-!
# One uniform estimate for every allowed offset

The row is compared with the two nearest binomial
coefficients. The price and the second difference
are measured in units of the same first difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.single (h : HighRange p n r s) (m : Model Z)
    (ha : a+p ≤ r*p) :
    highWidth p n s*twin m p n a s p ≤ ∑ i ∈ range p, tier m p n 0 (a+i+1) s := by
  have hp := h.width
  have hl := h.long
  rw [show (3*r+4)*p=3*(r*p)+4*p by ring] at hl
  have hn : a+p+3 ≤ n := by omega
  let N := n-(a+p/2)
  have hN : a+p/2+N=n := by unfold N; omega
  have hm : 3 ≤ N := by omega
  have hg := h.gain hm (by omega)
  have ht := h.price hm (by omega)
  rw [high_midpoint m hn h.s_pos hN,highWidth,mul_assoc]
  apply le_trans _ (high_averaged_rows m hn h.s_pos hp hN)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  linarith only [hg,ht]

theorem HighRange.shifted (H : HighRange p n r s) (m : Model Z) (hr : 1 ≤ R)
    (ha : Room p R n 0 (a+(h+p))) (hs : s ≤ R) (hb : a+(h+p) ≤ r*p) :
    highWidth p n s*twin m p n a s (h+p) ≤
    ∑ t ∈ range p, twin m p n (a+t+1) s h := by
  have hl := H.single m (show a+h/2+p ≤ r*p by omega)
  have hu := H.single m (show a+(h+1)/2+p ≤ r*p by omega)
  have he := mul_le_mul_of_nonneg_left (twin_add m H.hp hr ha hs) H.effective.le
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
