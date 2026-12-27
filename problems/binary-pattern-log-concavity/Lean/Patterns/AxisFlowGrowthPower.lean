import Patterns.AxisFlowBoxShift

/-!
# A scale-independent growth multiplier

At a fixed nonnegative total increment x the quantity
(1+x/n)^n is increasing with the number of steps.
A tangent estimate gives a lower bound uniform over
all widths beyond the chosen integer threshold.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p n i j s t k : ℕ} {a b x y u v : ℝ}

theorem tangent_product (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a^n * (((n:ℝ)+1)*b - n*a) ≤ b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : 0 ≤ a^n * ((n:ℝ)+1) * (b-a)^2 := by positivity
    rw [Nat.cast_succ,pow_succ a,pow_succ b (n+1)]
    linarith only [he,mul_le_mul_of_nonneg_right ih hb]

theorem growth_power (hx : 0 ≤ x) (hi : 1 ≤ i) (hn : i ≤ n) :
    (1+x/i)^i ≤ (1+x/n)^n := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hn' : 0 < n := by omega
    rw [Nat.cast_succ]
    have ht := tangent_product (show 0 ≤ 1+x/n by positivity)
      (show 0 ≤ 1+x/((n:ℝ)+1) by positivity) n
    have he : ((n:ℝ)+1)*(1+x/(n+1))-n*(1+x/n)=1 := by
      field_simp
      <;> ring
    rw [he,mul_one] at ht
    exact ih.trans ht

theorem growth_square (hp : 32 ≤ p) (hx : 15/4 ≤ x) :
    2+20/9*x^2 ≤ (1+x/p)^p := by
  have hh : 0 ≤ x := by linarith
  have ht := growth_power hh (by decide : 1 ≤ 32) hp
  norm_num only [Nat.cast_ofNat] at ht
  have hl : 31/20*x ≤ (1+x/32)^16 := by
    have he := tangent_product (by norm_num : (0:ℝ) ≤ 1+15/4/32)
      (show 0 ≤ 1+x/32 by positivity) 15
    norm_num at he
    linarith only [he,hx]
  apply le_trans _ ht
  rw [show (32:ℕ)=16*2 by decide,pow_mul]
  have hu := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [hu,pow_le_pow_left₀ (by norm_num) hx 2]

end Patterns.Weighted.AxisFlow
