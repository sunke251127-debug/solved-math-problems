import Patterns.LengthBinomial

/-! Choosing a distinguished part in a power. A forward shift
of the reserve counts a marked interior position. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def advance (f : Coeffs) (n : ℕ) := f (n+1)

theorem advance_product {f : Coeffs} (hf : f 0=0) (g : Coeffs) :
    advance (f ⊛ g) = advance f ⊛ g := by
  funext n
  unfold advance convolve
  rw [sum_range_succ']
  simp only [hf,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub]

theorem scale_product (c : ℝ) (f g : Coeffs) :
    (c • f) ⊛ g = c • (f ⊛ g) := by
  funext n
  simp only [convolve,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem power_rules (m : Coeffs) (s : ℕ) :
    moment (parts m (s+1)) = ((s:ℝ)+1) • (moment m ⊛ parts m s) ∧
    reserve (s+1) (parts m (s+1)) = ((s:ℝ)+1) • (reserve 1 m ⊛ parts m s) := by
  induction s with
  | zero =>
    have h (f : Coeffs) : f ⊛ parts m 0 = f := by
      rw [comm]
      funext n
      simp [convolve,parts]
    simp [parts_one,h]
  | succ s ih =>
    rw [show parts m (s+1+1)=m ⊛ parts m (s+1) by rfl,moment_product,
      show s+1+1=1+(s+1) by omega,reserve_product,ih.1,ih.2,
      comm m (_ • _),comm m (_ • _),scale_product,scale_product,assoc,assoc,
      comm (parts m s) m]
    have h : m ⊛ parts m s = parts m (s+1) := rfl
    rw [h]
    constructor <;> funext i <;>
      simp only [Nat.cast_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem Kernel.marked {m : Coeffs} (hm : Kernel m) {s : ℕ} (hs : 1 ≤ s) :
    Precedes (advance (reserve s (parts m s))) (moment (parts m s)) := by
  have h : Precedes (advance (reserve 1 m)) (moment m) := by
    intro i j hij
    simp only [advance,reserve,moment,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    linarith only [mul_le_mul_of_nonneg_left (hm.cross i j 1 hij)
      (show 0 ≤ (i:ℝ)*j by positivity)]
  obtain _|s := s
  · omega
  cases s with
  | zero => simpa [parts_one] using h
  | succ s =>
    have hg := (hm.factors (s+1) (by omega)).reg
    have ha := h.product hg
    have he := advance_product (show reserve 1 m 0 = 0 by simp [reserve,hm.zero]) (parts m (s+1))
    rw [← he] at ha
    rw [(power_rules _ (s+1)).1,(power_rules _ (s+1)).2]
    intro i j hij
    simp only [advance,Pi.smul_apply,smul_eq_mul]
    have ht := mul_le_mul_of_nonneg_left (ha i j hij) (sq_nonneg (((s+1:ℕ):ℝ)+1))
    unfold advance at ht
    linarith only [ht]

end Patterns.Length
