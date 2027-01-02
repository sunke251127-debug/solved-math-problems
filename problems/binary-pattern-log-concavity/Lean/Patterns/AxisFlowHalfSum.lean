import Patterns.AxisFlowHalf

/-!
# A rounded midpoint for the sum of single steps

The quantity floor(ip/2) is additive over a two-slot
jump. For an ordinary step the paired costs have sum
at most twice the rounded destination plus two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem deep_rounded_sum (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n (i+1) a) (hs : s ≤ R) (hc : Half p n (i+1) a s) :
    (p:ℝ) * (keep n s * tier m p n 0 (a+(i+1)*p/2) s) ≤
      ∑ t ∈ range p, tier m p n 0 (a+t+1+i*p/2) s := by
  have hw : (i+1)*p = i*p+p := by ring
  have hh : p ≤ (i+1)*p := by omega
  have hb := ha.last (by omega : a+(i+1)*p/2+1 ≤ a+(i+1)*p)
  have hu := deep_one_retained m hp hr hb hs (by unfold Half at hc; omega)
  have hl :
      ∑ _t ∈ range p, keep n s * tier m p n 0 (a+(i+1)*p/2) s ≤
      ∑ t ∈ range p, tier m p n 0 (a+t+1+i*p/2) s := by
    apply reflection_le
    intro t ht
    have h := mem_range.mp ht
    have h₁ := ha.last (by omega : a+t+1+i*p/2 ≤ a+(i+1)*p)
    have h₂ := ha.last (by omega : a+(p-1-t)+1+i*p/2 ≤ a+(i+1)*p)
    have hf := deep_midpoint_sum m hp hr (Nat.zero_le _) h₁ h₂ hb hs (by omega)
    linarith only [hu,hf]
  simpa only [sum_const,card_range,nsmul_eq_mul] using hl

theorem rounded_sum (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) (hc : Half p n (i+1) a s) :
    (p:ℝ) * (keep n s * tier m p n 0 (a+(i+1)*p/2) s) ≤
      ∑ t ∈ range p, tier m p n 0 (a+t+1+i*p/2) s :=
  deep_rounded_sum m (by omega) hr (ha.deep hp) hs hc

theorem half_jump (a i p : ℕ) : a+p+i*p/2 = a+(i+2)*p/2 := by
  rw [Nat.add_mul]
  omega

end Patterns.Weighted.AxisFlow
