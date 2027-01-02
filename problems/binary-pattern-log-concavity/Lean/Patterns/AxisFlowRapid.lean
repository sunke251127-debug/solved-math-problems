import Patterns.AxisFlowBoxPower
import Patterns.AxisFlowFourMass

/-!
# Growth when at most three left dimers are unmatched

A power with at least 24 steps is bounded below
by its 24-step version. The tangent at 4 leaves
a linear margin in the score k.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p k s q t d n : ℕ}

theorem rapid_factor (hk : 278 ≤ k) (hs : k ≤ s+1) (hd : 24 ≤ d) (hn : 0 < n)
    (h : 3*n ≤ 10*d) :
    15000000*(k:ℝ) ≤ (1+(s:ℝ)/n)^d := by
  let x := (d:ℝ)*(s/n)
  have hx : 0 ≤ x := by unfold x; positivity
  have hg : 3*((k:ℝ)-1) ≤ 10*x := by
    have hs' : (k:ℝ) ≤ s+1 := by exact_mod_cast hs
    have h' : 3*(n:ℝ) ≤ 10*d := by exact_mod_cast h
    unfold x
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) s)]
  have hl := growth_power hx (by decide : 1 ≤ 24) hd
  have he : x/d=(s:ℝ)/n := by
    have hd' : 0 < d := by omega
    unfold x
    field_simp
  rw [he,Nat.cast_ofNat] at hl
  apply le_trans _ hl
  have ht := tangent_product (by norm_num : (0:ℝ) ≤ 4)
    (show 0 ≤ 1+x/24 by positivity) 23
  norm_num at ht
  have hk' : (278:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [ht,hk',hg]

theorem rapid_boxes (hp : 55 ≤ p) (hk : 278 ≤ k) (hs : k ≤ s+1)
    (ht : 5*(t+(p-4)) ≤ 11*p) (q : ℕ) :
    1000*(k:ℝ)*(p:ℝ)^4*boxes p s q t ≤ boxes p (s+1) (q+3) (t+(p-4)) := by
  let d := p-4-p/5
  have hd : 24 ≤ d := by unfold d; omega
  have hn : 3*(t+d) ≤ 10*d := by unfold d; omega
  have he := rapid_factor hk hs hd (by omega : 0 < t+d) hn
  have hf := (mul_le_mul_of_nonneg_right he (boxes_nn p s q t)).trans
    (box_power (t:=t) (d:=d) p q (by omega : 0 < t+d) le_rfl)
  have hu := four_gain p s q t (show p/5+d ≤ p-4 by unfold d; omega)
  have hm := four_short (by omega : 1 ≤ p)
  apply le_trans _ hu
  have hh := mul_le_mul hm hf
    (mul_nonneg (by positivity) (boxes_nn _ _ _ _))
    (sum_nonneg fun _ _ => boxes_nn _ _ _ _)
  linarith only [hh]

end Patterns.Weighted.AxisFlow
