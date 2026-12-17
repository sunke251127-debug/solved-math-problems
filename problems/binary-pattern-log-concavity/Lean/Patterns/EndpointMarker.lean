import Patterns.LowSlope
import Patterns.DimerHorizontal

/-! Explicit insertion kernel A + l A/x, its companion, and the sharp
coefficient comparison of the shifted monomer pair with p^2 dominoes. -/

noncomputable section
namespace Patterns.Weighted.Endpoint
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

def blend (p : ℕ) (l : ℝ) : Coeffs :=
  step p + l • (fun i => step p (i+1))

def companion (B : Coeffs) : Coeffs := fun i => moment B (i+1) - moment B i

variable {p i j n : ℕ} {l : ℝ} {B X : Coeffs}

theorem companion_prefix (B : Coeffs) : unitPart ⊛ companion B = moment B := by
  funext n
  induction n with
  | zero => simp [moment,convolve,unitPart]
  | succ n ih => rw [unit_step, ih, companion]; ring

theorem blend_nn (p : ℕ) (hl : 0 ≤ l) (n : ℕ) : 0 ≤ blend p l n :=
  add_nonneg ((step_kernel p).nn n) (mul_nonneg hl ((step_kernel p).nn _))

theorem blend_zero (p : ℕ) (l : ℝ) : blend p l 0 = 0 := by
  simp [blend,(step_kernel p).zero, step_value]

private theorem blend_at (l : ℝ) (hi : 0 < i) (hp : i ≤ p) :
    blend p l i = (1+l)*i-1 := by
  obtain _|i := i
  · omega
  simp only [blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, step_value,
    min_eq_left hp, min_eq_left (by omega : i ≤ p), Nat.cast_succ]
  ring

private theorem blend_after (l : ℝ) (hp : p < i) :
    blend p l i = (1+l)*p := by
  obtain _|i := i
  · omega
  simp only [blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, step_value,
    min_eq_right hp.le, min_eq_right (by omega : p ≤ i)]
  ring

theorem blend_mono (p : ℕ) (hl : 0 ≤ l) : Monotone (blend p l) := by
  have h : Monotone (step p) := by
    apply monotone_nat_of_le_succ
    intro n
    rcases n with _|n
    · rw [(step_kernel p).zero]
      exact (step_kernel p).nn _
    rw [step_value, step_value]
    exact_mod_cast min_le_min_right p (Nat.le_succ n)
  exact fun _ _ hij => add_le_add (h hij) (mul_le_mul_of_nonneg_left
    (h (Nat.succ_le_succ hij)) hl)

private theorem jumps (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ p) (hl : 0 ≤ l) :
    blend p l (j+1)-blend p l j ≤ blend p l (i+1)-blend p l i := by
  rcases eq_or_lt_of_le hij with e|lt
  · subst j; exact le_rfl
  rw [blend_at l hi (by omega), blend_at l (by omega : 0 < i+1) (by omega : i+1 ≤ p),
    blend_at l (by omega : 0 < j) hj]
  rcases hj.eq_or_lt with e|lt'
  · rw [e, blend_after l (Nat.lt_succ_self _), Nat.cast_succ]
    linarith
  rw [blend_at l (by omega : 0 < j+1) (by omega : j+1 ≤ p),Nat.cast_succ,Nat.cast_succ]
  linarith

private theorem companion_eq (B : Coeffs) (i : ℕ) :
    companion B i = B i + (i+1:ℝ)*(B (i+1)-B i) := by
  simp only [companion, moment, Nat.cast_succ]
  ring

theorem companion_order (p : ℕ) (hl : 0 ≤ l) :
    Precedes (companion (blend p l)) (blend p l) := by
  intro i j hij
  have h := blend_mono p hl
  have hm : 0 ≤ blend p l (i+1)-blend p l i :=
    sub_nonneg.mpr (h (Nat.le_succ i))
  rw [companion_eq, companion_eq, add_mul (blend p l j), add_mul (blend p l i), mul_comm (blend p l j)]
  apply add_le_add le_rfl
  by_cases hi : i = 0
  · rw [hi, blend_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by subst i; simpa only [blend_zero] using hm)) (blend_nn p hl _)
  by_cases hj : p < j
  · rw [blend_after l (by omega : p < j+1), blend_after l hj, sub_self, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) hm) (by positivity)
  have hc : (j+1:ℝ)*blend p l i ≤ (i+1:ℝ)*blend p l j := by
    rw [blend_at l (by omega : 0 < i) (by omega : i ≤ p),
        blend_at l (by omega : 0 < j) (by omega : j ≤ p)]
    have ht : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith only [ht,mul_le_mul_of_nonneg_left ht hl]
  have hs := jumps (by omega : 0 < i) hij (le_of_not_gt hj) hl
  linarith only [mul_le_mul_of_nonneg_right hc hm,
    mul_le_mul_of_nonneg_left hs (mul_nonneg (show (0:ℝ) ≤ j+1 by positivity)
      (blend_nn p hl i))]

theorem shifted_square (p n : ℕ) :
    (p:ℝ)^2 * domino p n ≤ (step p ⊛ step p) (n+1) := by
  have e := double_sum p (parts unitPart 0) (n+1)
  simp only [identity_right, potential, free_pair, Nat.add_sub_cancel] at e
  rw [e,domino_at]
  let f (i j : ℕ) : ℝ := ((n+1-(i+j+3):ℕ):ℝ)
  have hf (i j : ℕ) (hi : i ∈ range p) (hj : j ∈ range p) :
      2*((n-p-1:ℕ):ℝ) ≤ f i j+f (p-1-i) (p-1-j) := by
    rw [mem_range] at hi hj
    unfold f
    exact_mod_cast (show 2*(n-p-1) ≤ n+1-(i+j+3)+(n+1-(p-1-i+(p-1-j)+3)) by omega)
  have ht := sum_le_sum (s:=range p) fun i hi =>
    sum_le_sum (s:=range p) fun j hj => hf i j hi hj
  rw [reflected_sum] at ht
  simp only [sum_const, card_range, nsmul_eq_mul] at ht
  unfold f at ht
  linarith only [ht]

end Patterns.Weighted.Endpoint
