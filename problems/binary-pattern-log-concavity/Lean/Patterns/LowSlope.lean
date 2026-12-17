import Patterns.DimerMixture
import Patterns.DimerFactors

/-! A quantitative form of the ordered-row argument for arbitrary nonnegative
coefficient rows. The constants add under convolution, and the same middle
row can control two different neighbors. -/

noncomputable section
namespace Patterns.Weighted.Low
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

structure Growth (c B : ℝ) (X : Coeffs) : Prop where
  order : Precedes (moment X) (c • X + unitPart ⊛ X)
  bound : ∀ i, c * moment X i ≤ B * (c * X i + (unitPart ⊛ X) i)

variable {c B C : ℝ} {X Y Z : Coeffs}

private theorem growth_convolve (h : Growth c B X) (hY : Kernel Y) (n : ℕ) :
    c * (moment X ⊛ Y) n ≤ B * (c * (X ⊛ Y) n + (unitPart ⊛ X ⊛ Y) n) := by
  rw [← Length.assoc]
  simp only [convolve, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hb := h.bound i
  unfold convolve at hb
  linarith only [mul_le_mul_of_nonneg_right hb (hY.nn (n-i))]

theorem Growth.product (hx : Growth c B X) (hy : Growth c C Y)
    (hX : Kernel X) (hY : Kernel Y) : Growth c (B+C) (X ⊛ Y) := by
  constructor
  · have a := Precedes.product hx.order hY
    have b := Precedes.product hy.order hX
    rw [Length.add_left,scale_product,Length.assoc] at a b
    rw [Length.comm Y X,Length.comm (moment Y) X] at b
    intro i j hij
    rw [moment_product]
    specialize a i j hij
    specialize b i j hij
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
    linarith only [a,b]
  · intro i
    have b := growth_convolve hy hX i
    rw [Length.comm Y X,Length.comm (moment Y) X] at b
    rw [moment_product,Pi.add_apply,mul_add,add_mul]
    exact add_le_add (growth_convolve hx hY i) b

private theorem order_shrink (h : Slope X) (hX : Kernel X) (hc : c ≤ 1/2) :
    Precedes (moment X) (c • X + unitPart ⊛ X) := by
  intro i j hij
  have a := h i j hij
  simp only [moment, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a ⊢
  have b : (0:ℝ) ≤ (1/2-c)*(j-i : ℝ)*X i*X j :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc)
      (sub_nonneg.mpr (by exact_mod_cast hij))) (hX.nn i)) (hX.nn j)
  linarith only [a,b]

theorem growth_unit (hc : c ≤ 1/2) : Growth c 1 unitPart := by
  refine ⟨order_shrink slope_unit unit_kernel hc,?_⟩
  rintro (_|i)
  · simp [moment,free_pair,unit_kernel.zero]
  · simp only [moment,free_pair, Nat.add_sub_cancel, Nat.cast_succ,
      unitPart, Nat.succ_ne_zero, if_false]
    nlinarith [show (0:ℝ) ≤ i by positivity]

theorem growth_capped (p : ℕ) (hc : c ≤ 1/2) : Growth c 1 (capped p) := by
  refine ⟨order_shrink (slope_capped p) (capped_kernel p) hc,?_⟩
  intro i
  by_cases hi : 1 ≤ i ∧ i ≤ p
  · rw [Length.comm,← Avoid.step,show i=i-1+1 by omega,step_value,min_eq_left (by omega)]
    simp only [moment,Nat.sub_add_cancel hi.1,capped,if_pos hi,Nat.cast_sub hi.1,Nat.cast_one]
    nlinarith [show (1:ℝ) ≤ i by exact_mod_cast hi.1]
  · have hn := convolve_nn unit_kernel.nn (capped_kernel p).nn i
    rw [moment,show capped p i=0 by simp [capped,hi]]
    simpa using hn

theorem growth_step (p : ℕ) (hc : c ≤ 1/2) : Growth c 2 (Avoid.step p) := by
  rw [show (2:ℝ)=1+1 by norm_num]
  exact (growth_capped p hc).product (growth_unit hc) (capped_kernel p) unit_kernel

theorem Growth.discount (h : Growth c B X) (hc : 0 ≤ c) (hb : 0 ≤ B)
    (hX : Kernel X) {n : ℕ} (hn : 1 ≤ n) (hi : X n ≤ X (n+1)) :
    B * ((X (n+1)-X n) * (unitPart ⊛ X) n) ≤ (B-c) * X n ^ 2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq := h.order n (n+1) (by omega)
  simp only [moment, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_succ, Length.unit_step] at hq
  have h1 : (0:ℝ) ≤ c * X n + (unitPart ⊛ X) n :=
    add_nonneg (mul_nonneg hc (hX.nn n)) (convolve_nn unit_kernel.nn hX.nn _)
  have h2 := mul_le_mul_of_nonneg_right hi h1
  have h3 := h.bound n
  unfold moment at h3
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hq hb, mul_le_mul_of_nonneg_left h2 hb,
    mul_le_mul_of_nonneg_right h3 (hX.nn n)]

theorem Growth.neighbors (h : Growth c B X) (hc : 0 ≤ c) (hb : 0 ≤ B)
    (hX : Kernel X) (hY : ∀ i, 0 ≤ Y i) (hZ : ∀ i, 0 ≤ Z i)
    (hy : Precedes Y X) (hz : Precedes X Z) {n : ℕ} (hn : 1 ≤ n)
    (hp : 0 < X n) (hi : X n ≤ X (n+1)) :
    B * ((Y (n+1)-Y n) * (unitPart ⊛ Z) n) ≤ (B-c) * (Y n * Z n) := by
  have a : (Y (n+1)-Y n) * X n ≤ (X (n+1)-X n) * Y n := by
    linarith only [hy n (n+1) (by omega)]
  have b := prefix_average hz n
  have h1 := convolve_nn unit_kernel.nn hZ n
  have e := mul_le_mul a b (mul_nonneg hp.le h1) (mul_nonneg (sub_nonneg.mpr hi) (hY n))
  have g := h.discount hc hb hX hn hi
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_left e hb,
    mul_le_mul_of_nonneg_right g (mul_nonneg (hY n) (hZ n))]

end Patterns.Weighted.Low
