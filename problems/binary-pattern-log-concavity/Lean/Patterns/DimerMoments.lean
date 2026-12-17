import Patterns.DimerBudget

/-! Moments distribute over steps and dimers. An unrestricted leg is
present in every slot. A monomer has one additional positive leg. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {a b u : Coeffs}

theorem left_mono (h : ∀ i, a i ≤ b i) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    (a ⊛ u) n ≤ (b ⊛ u) n := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hu _)

theorem right_mono (h : ∀ i, a i ≤ b i) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    (u ⊛ a) n ≤ (u ⊛ b) n := by rw [Length.comm,Length.comm u]; exact left_mono h hu n

theorem right_scale (x : ℝ) (a b : Coeffs) : a ⊛ (x • b) = x • (a ⊛ b) := by
  rw [Length.comm,scale_product,Length.comm b]

theorem moment_add (a b : Coeffs) : moment (a+b)=moment a+moment b := by
  funext n; simp [moment,mul_add]

theorem moment_scale (x : ℝ) (a : Coeffs) : moment (x • a)=x • moment a := by
  funext n; simp [moment,mul_left_comm]

theorem moment_unit : moment unitPart=unitPart+unitPart ⊛ unitPart := by
  funext n
  rw [Pi.add_apply,free_pair,moment]
  cases n <;> simp [unitPart,add_comm]

theorem moment_domino (p : ℕ) :
    moment (domino p) = ((p:ℝ)+2) • domino p+ (2:ℝ) • (unitPart ⊛ domino p) := by
  have ht : moment (domino p)=(p:ℝ) • domino p + delay (moment (unitPart ⊛ unitPart)) p := by
    funext n
    unfold domino moment delay
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases le_or_gt p n with h|h
    · simp only [Nat.cast_sub h]; ring
    · simp [Nat.sub_eq_zero_of_le h.le,free_pair]
  rw [ht,moment_product,moment_unit,Length.comm unitPart (unitPart+_),Length.add_left,Length.assoc]
  have he : unitPart ⊛ domino p=delay (unitPart ⊛ unitPart ⊛ unitPart) p := by
    rw [domino,Length.comm,delay_product _ _ _ (unit_kernel.product unit_kernel).zero,
      Length.comm _ unitPart]
  rw [he]
  funext n
  simp only [domino,delay,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem moment_leg (p n : ℕ) :
    2*step p n+(unitPart ⊛ step p) n ≤ moment (step p) n := by
  have hc (i : ℕ) : capped p i ≤ moment (capped p) i := by
    rw [moment,capped]
    split
    next h => simpa using (show (1:ℝ) ≤ i by exact_mod_cast h.1)
    simp
  unfold step
  rw [moment_product,moment_unit,Length.add_right,Length.swap (capped p)]
  simp only [Pi.add_apply]
  linarith only [left_mono hc unit_kernel.nn n]

theorem marked_leg (p : ℕ) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    2*(step p ⊛ u) n+(unitPart ⊛ step p ⊛ u) n ≤ (moment (step p) ⊛ u) n := by
  have h : ∀ i, ((2:ℝ) • step p+unitPart ⊛ step p) i ≤ moment (step p) i := moment_leg p
  have ht := left_mono h hu n
  rw [Length.add_left,scale_product,Length.assoc] at ht
  exact ht

theorem domino_excess (p : ℕ) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    (step p ⊛ moment (domino p) ⊛ u) n ≤
      2*(moment (step p) ⊛ domino p ⊛ u) n + ((p:ℝ)-2)*(step p ⊛ domino p ⊛ u) n := by
  rw [moment_domino,Length.add_left,scale_product,scale_product,Length.assoc,
    Length.add_right,right_scale,right_scale,Length.swap (step p) unitPart]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [marked_leg p (convolve_nn (domino_nn p) hu) n]

end Patterns.Weighted.Dimer
