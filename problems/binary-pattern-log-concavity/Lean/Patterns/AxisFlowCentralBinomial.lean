import Mathlib.Analysis.Complex.ExponentialBounds
import Patterns.AxisFlowCentral

/-!
# A full-width shift of the empty binomial row

Only the spare length for the order is required.
The ratio of consecutive binomials is bounded
before taking a product over a full width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem Inside.base_ratio (h : Inside p n 0 (a+1) s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 1 ≤ s) :
    tier m p n 0 a s ≤ (5/(p:ℝ)+1)*tier m p n 0 (a+1) s := by
  obtain ⟨s,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have hp' : (55:ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p:ℝ) := by linarith only [hp']
  have hl : 200*((a:ℝ)+1)+47*((s:ℝ)+1)*p ≤ 200*n := by
    unfold Inside at h
    rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at h
    exact_mod_cast h
  have he : (p:ℝ)*((s:ℝ)+1) ≤ 5*((n:ℝ)-(a+1)-s) := by
    linarith only [hl,hp',mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α:=ℝ) s),
      Nat.cast_nonneg (α:=ℝ) s]
  have ht := base_first m p n (a+1) s
  rw [Nat.cast_succ] at ht
  rw [base_step,add_mul,one_mul,add_comm (5/(p:ℝ)*_)]
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div,le_div_iff₀ hp₀]
  have hh := congrArg (fun y : ℝ => (p:ℝ)*y) ht
  dsimp only at hh
  linarith only [mul_le_mul_of_nonneg_right he (base_nn m p n (a+1) s),hh]

theorem Inside.base_product (h : Inside p n 0 (a+d) s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 1 ≤ s) :
    tier m p n 0 a s ≤ (5/(p:ℝ)+1)^d*tier m p n 0 (a+d) s := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply le_trans (ih (h.earlier (by omega : a+d ≤ a+(d+1))))
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    exact mul_le_mul_of_nonneg_left (h.base_ratio m hp hs) (by positivity)

theorem shift_power (hp : 55 ≤ p) : (5/(p:ℝ)+1)^p ≤ 243 := by
  have hp' : 0 < p := by omega
  have ht := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (5/(p:ℝ))) p
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity)] at ht
  apply ht.trans
  have hu := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 5
  rw [← Real.exp_nat_mul] at hu
  norm_num at hu
  exact hu

end Patterns.Weighted.AxisFlow
