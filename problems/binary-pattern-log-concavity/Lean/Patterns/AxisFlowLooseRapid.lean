import Patterns.AxisFlowLooseTransfer

/-!
# Growth in the near-boundary transfer

Use a quadratic estimate at width six and a
cubic estimate up to width 54. Larger widths
retain the previous bound with its full power.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_growth (hp : 6 ≤ p) (hw : p ≤ 54) (hk : 1000000000 ≤ k)
    (hx : 0 ≤ x) (hl : (k:ℝ) ≤ 7*x+1) :
    1000*(k:ℝ)*(p:ℝ)^4 ≤ (1+x/((p-4:ℕ):ℝ))^(p-4) := by
  have hh : (1000000000:ℝ) ≤ k := by exact_mod_cast hk
  rcases hp.eq_or_lt with he|he
  · subst p
    apply le_trans _ (growth_power hx (by decide : 1 ≤ 2) (by decide : 2 ≤ 6-4))
    norm_num
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)/14)
        (show (k:ℝ)/14 ≤ 1+x/2 by linarith only [hl]) 2,
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k),hh]
  apply le_trans _ (growth_power hx (by decide : 1 ≤ 3) (by omega : 3 ≤ p-4))
  have hu : (p:ℝ) ≤ 54 := by exact_mod_cast hw
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh 2) (Nat.cast_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg p) hu 4) (Nat.cast_nonneg k)
  rw [Nat.cast_ofNat]
  linarith only [h₁,h₂,pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)/21)
    (show (k:ℝ)/21 ≤ 1+x/3 by linarith only [hl]) 3,hh]

theorem loose_rapid (hp : 6 ≤ p) (hk : 1000000000 ≤ k) (hs : k ≤ s+1)
    (ht : 5*(t+(p-4)) ≤ 11*p) (q : ℕ) :
    1000*(k:ℝ)*(p:ℝ)^4*boxes p s q t ≤ boxes p (s+1) (q+3) (t+(p-4)) := by
  rcases lt_or_ge p 55 with hw|hw
  · let d := p-4
    let n := t+d
    have hd : 0 < d := by unfold d; omega
    have hn : 0 < n := by unfold n; omega
    let x := (d:ℝ)*(s/n)
    have hx : 0 ≤ x := by unfold x; positivity
    have hl : (k:ℝ) ≤ 7*x+1 := by
      have h₁ : (k:ℝ) ≤ s+1 := by exact_mod_cast hs
      have h₂ : (n:ℝ) ≤ 7*d := by
        exact_mod_cast (show n ≤ 7*d by unfold n d; omega)
      unfold x
      rw [← mul_div_assoc,← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg s)]
    have hh := loose_growth hp (by omega) hk hx hl
    have he : x/((p-4:ℕ):ℝ)=(s:ℝ)/n := by
      change (d:ℝ)*(s/n)/d = _
      field_simp
    rw [he] at hh
    have ha := box_power (s:=s) (t:=t) (d:=d) p q hn le_rfl
    have hb := (mul_le_mul_of_nonneg_right hh (boxes_nn p s q t)).trans ha
    have hg := four_gain p s q t (show 0+d ≤ d by omega)
    simp only [zero_add,Finset.sum_range_one,boxes_zero (by omega : 1 ≤ p),one_mul] at hg
    exact hb.trans hg
  exact rapid_boxes hw (by omega) hs ht q

end Patterns.Weighted.AxisFlow
