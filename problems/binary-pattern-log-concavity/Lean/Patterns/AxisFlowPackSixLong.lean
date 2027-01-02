import Patterns.AxisFlowPackSixReady

/-!
# The comparison for remaining large times

When t is at least three times q, the forward product is
bounded by the same quotient as the reverse product.
The argument allows any positive separation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {a b c d : ℝ}

namespace SixCheck

theorem tail_sign (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let q := 1+a
    let l := 1+b
    let s := q+2*l-1+c
    let t := 3*q+d
    q*(3*s+6)*(t+4*l)*(t+4*l+1)*(q+1) ≤
      (q+1+2*l)*(q+l)*(3*s+5)*(t+1)*(t+2) := by
  dsimp only
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem long_ratio {s q d t : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hs : q+2*d ≤ s+1) (ht : 3*q ≤ t) :
    factor false s q d t ≤ fiveRatio q d := by
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₂ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₃ : (q:ℝ)+2*d ≤ s+1 := by exact_mod_cast hs
  have h₄ : 3*(q:ℝ) ≤ t := by exact_mod_cast ht
  have hq' : 0 < q := by omega
  have h := tail_sign (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    (show 0 ≤ (s:ℝ)-((q:ℝ)+2*d-1) by linarith only [h₃]) (sub_nonneg.mpr h₄)
  dsimp only at h
  rw [show 1+((q:ℝ)-1)=q by ring,show 1+((d:ℝ)-1)=d by ring,
    show (q:ℝ)+2*d-1+((s:ℝ)-(q+2*d-1))=s by ring,
    show 3*(q:ℝ)+((t:ℝ)-3*q)=t by ring] at h
  simp only [factor,up,down,Bool.false_eq_true,if_false,fiveRatio]
  field_simp
  linarith only [h]

end SixCheck

end Patterns.Weighted.AxisFlow
