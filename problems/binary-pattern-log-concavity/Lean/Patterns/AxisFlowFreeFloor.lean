import Patterns.AxisFlowTwinBoost

/-!
# A mean bound using the actual length

The mean of the remaining length is at least the
reserve after every slot takes the longest step.
An offset budget M can cover all recursive calls.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch

variable {Z : ℝ} {p R n i j a b c s d u v h l t M r : ℕ} {X Y L U : ℝ}

theorem free_floor (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R+1)
    (ha : Room p R n i a) (hs : s ≤ R) (hb : a+i*p ≤ M) :
    (n:ℝ)-M-s ≤ freeMean (tier m p n i a) s := by
  have hp' : 1 ≤ p := by omega
  induction i generalizing a with
  | zero =>
    rw [empty_mean m hp' ha (by omega),Nat.cast_sub ha.le]
    rw [zero_mul,add_zero] at hb
    have hh : (a:ℝ) ≤ M := by exact_mod_cast hb
    linarith only [hh]
  | succ i ih =>
    have h := (interlace m hp hr (by omega : i ≤ R) n).2.bounds hp' ha hs
    rw [Nat.succ_mul] at hb
    exact (ih (by omega) (ha.step le_rfl) (by omega)).trans h.1

theorem order_reserve (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R+1)
    (ha : Room p R n i a) (hs : s ≤ R) (hb : a+i*p ≤ M) :
    ((n:ℝ)-M-s)*tier m p n i a s ≤ ((s:ℝ)+1)*tier m p n i a (s+1) := by
  have ht := tier_pos m (by omega : 1 ≤ p) ha (show s ≤ 2*R by omega)
  have he := mul_le_mul_of_nonneg_right (free_floor m hp hr hi ha hs hb) ht.le
  rw [mean_mul ht,firstMoment] at he
  exact he

theorem step_cost (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R+1)
    (ha : Room p R n i (a+d)) (hs : s ≤ R) (hb : a+d+i*p ≤ M)
    (hn : M+s < n) :
    (1-(d:ℝ)*s/((n:ℝ)-M-s))*tier m p n i a s ≤ tier m p n i (a+d) s := by
  have hn' : (M:ℝ)+s < n := by exact_mod_cast hn
  have hl : 0 < (n:ℝ)-M-s := by linarith
  have hp' : 1 ≤ p := by omega
  have he := ha.earlier (by omega : a ≤ a+d)
  cases s with
  | zero => simp only [tier_mass m he,tier_mass m ha,Nat.cast_zero,mul_zero,zero_div,
      sub_zero,one_mul,le_refl]
  | succ s =>
    have hh := tier_cost m hp' ha (show s ≤ 2*R by omega)
    have ht := order_reserve m hp hr hi he (by omega : s ≤ R) (by omega : a+i*p ≤ M)
    have hf := tier_pos m hp' he (show s ≤ 2*R by omega)
    rw [sub_mul,one_mul,div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ hl]
    push_cast at hl ⊢
    linarith only [mul_le_mul_of_nonneg_left hh hl.le,
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) d),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hf.le]

end Patterns.Weighted.AxisFlow
